import P.PureShimuraBounds.AlgebraicPointConditions.BallCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.CardCondition_7
open PureShimura MvPolynomial
theorem evalIdentity_270 {κ : Type} {P : MvPolynomial κ ℂ} {e : ℕ} (h : P.IsHomogeneous e) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ e * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m u => ?_
  rw [← h (mem_support_iff.1 u), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]
theorem neIffEval : BallCondition_6 := fun hilImpl D κ _ r θ θ' Θ k l a c Y w ω ⟨⟨_, _, e⟩, ⟨x, hx⟩, ir⟩ d => by
  have constantCoeffEqAdd : Y ⊆ D.X := fun y u => (e.le u).1
  obtain ⟨n, t, e, P, p1, p2, p3Impl⟩ := c.inv x (constantCoeffEqAdd hx)
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  have v : ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ eval (θ y) (aeval (fun i => a (i, j)) (P t)) = (s * Θ y j ^ l) ^ e * eval (Θ y) (P t) := fun y u =>
    (c.par y u).imp fun s q => ⟨q.1, by
      rw [← evalIdentity_270 (p1 t), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      refine (comp_aeval_apply _ (aeval (θ y)) _).trans (congrArg (aeval · (P t)) (funext fun i => (congrFun q.2 (i, j)).trans ?_))
      simp only [Pi.smul_apply, smul_eq_mul]
      ring⟩
  refine ⟨iteratedTower 2 (r + w + e + 16) * (ω + 1) ^ (r + w + e + 16), fun g => ?_⟩
  obtain ⟨Q, q0, ⟨⟨i, ilImpl, q1Impl⟩, -⟩, q2Impl⟩ := hilImpl _ _ Unit Θ ⊤ ⊤ w ω e (r + w + e + 16) Y (fun _ i => P (g i)) le_rfl
    (by rw [IntermediateField.relrank_self]; exact Nat.one_le_cast.2 (by omega)) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by omega) (by omega) (by omega) d fun _ i => ⟨p1 _, fun _ => trivial⟩
  refine ⟨Q, q0, ⟨⟨i, ilImpl, q1Impl⟩, fun _ => trivial⟩, fun y u => ?_⟩
  obtain z | z := ir _ _ ⟨{fun y => eval (θ y) (rename g Q)}, Set.singleton_subset_iff.2 ⟨i, _, q1Impl.rename_isHomogeneous, fun _ => trivial, rfl⟩, rfl⟩
    ⟨{fun y => eval (θ y) (aeval (fun i => a (i, j)) (P t))}, Set.singleton_subset_iff.2 ⟨_, _, (p1 t).aeval _ fun i => c.hom.2 (i, j),
      fun _ => trivial, rfl⟩, rfl⟩ fun y u => (ne_or_eq (eval (Θ y) (P t)) 0).imp (fun o => ⟨constantCoeffEqAdd u, fun f m => m ▸ by
        have := (evalIdentity_270 q1Impl (eval (Θ y) (P t)) (θ y ∘ g)).symm.trans ((congrArg (eval · Q) (funext fun i => (mul_comm _ _).trans
          ((p3Impl y (constantCoeffEqAdd u)).1 (g i)))).trans ((evalIdentity_270 q1Impl (θ y t) _).trans (mul_eq_zero_of_right _ (q2Impl y u ()))))
        exact (eval_rename g _ Q).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ o))⟩)
      fun o => ⟨constantCoeffEqAdd u, fun f m => m ▸ (v y (constantCoeffEqAdd u)).elim fun s q => q.2.trans (mul_eq_zero_of_right _ o)⟩
  · exact (eval_rename g _ Q).symm.trans ((z u).2 _ rfl)
  obtain ⟨s, s0, q⟩ := v x (constantCoeffEqAdd hx)
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ n))) p2 (q.symm.trans ((z hx).2 _ rfl))).elim

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.CardCondition_7
