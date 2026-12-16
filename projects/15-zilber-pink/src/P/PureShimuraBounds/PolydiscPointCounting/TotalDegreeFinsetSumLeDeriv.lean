import P.PureShimuraBounds.PolydiscPointCounting.BijSubmatrixMulEquiv
import P.PureShimuraBounds.PolydiscPointCounting.ValuationSubringInProofMono

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura Matrix Complex Filter Topology MvPolynomial

theorem aevalLeMul {r r' b : ℕ} {P : MvPolynomial (Fin r) ℂ} {Q : Fin r → MvPolynomial (Fin r') ℂ} (p : P.totalDegree ≤ b)
    (h : ∀ l, (Q l).totalDegree ≤ b) : (aeval Q P).totalDegree ≤ b * b := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h l))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (((Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree hm)).trans p)
theorem ev {r r' : ℕ} (P : MvPolynomial (Fin r) ℂ) (Q : Fin r → MvPolynomial (Fin r') ℂ) (x : V r') :
    eval x (aeval Q P) = eval (fun l => eval x (Q l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem differentialEqAevalAeval {r : ℕ} {f : ℂ → V r} {f' : V r} (h : ∀ i, HasDerivAt (f · i) (f' i) 0) (P : MvPolynomial (Fin r) ℂ) :
    HasDerivAt (fun u => eval (f u) P) (∑ i, f' i * eval (f 0) (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, apply_ite, add_comm,
      mul_comm, mul_left_comm]

theorem subFinrank (c2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) : GeneralTypeIsAlgebraicCondition := by
  intro D M M' b r r' q O O' ψ ψ' G G' S₀ S₁ Q hb natDegreeBound topIdentity_2 f dq h b' l
  obtain ⟨K⟩ := c2 D
  obtain ⟨Ω, oneMemPow, powBoundInProof⟩ := f.aevalEqPolynomial
  obtain ⟨Γ, g1, g2⟩ := f.idealIdentity
  have b1Impl : 65536 ≤ b := hb
  have nb : (b + 2) * b ≤ b' := (instValuationSubringMax (by omega) le_rfl le_rfl).2.2.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans ((ackBound hb).trans l))
  have e : ∀ y ∈ O', ∀ P, eval (ψ' y) (aeval Q P) = eval (ψ y) P := fun y hy P => by
    rw [ev, ← funext (h y hy).2.2.1]
  have g : ∀ y ∈ O', finrankEqSubmodule b (‖y‖ + ‖ψ y‖) ≤ finrankEqSubmodule b' (‖y‖ + ‖ψ' y‖) := fun y hy => by
    have a := (h y hy).2.2.2
    have := norm_nonneg y
    have := norm_nonneg (ψ' y)
    have b2Impl : (65536 : ℝ) ≤ b := by exact_mod_cast b1Impl
    refine le_trans ?_ (powBoundInProof_782 (b := b) (by omega) (by nlinarith) nb (by positivity))
    rw [finrankEqSubmodule] at a
    rw [finrankEqSubmodule, pow_mul, pow_add]
    have z1Impl : (b : ℝ) ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    have z2Impl : 1 + ‖y‖ ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    generalize (b : ℝ) * (1 + (‖y‖ + ‖ψ' y‖)) = Z at a z1Impl z2Impl
    have powMemAddSubmonoid : Z ≤ Z ^ b := le_self_pow₀ (by linarith) (by omega)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [sq, ← mul_assoc, mul_comm]
    exact mul_le_mul (by nlinarith) z1Impl (by linarith) (by nlinarith)
  refine ⟨⟨f.differentiableAtGtTop.1.trans (by nlinarith), fun y hy => f.differentiableAtGtTop.2 y (topIdentity_2 hy)⟩, fun γ m u y hy => f.inv γ ((show D.subMembership M' ≤ D.subMembership M from
    Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 natDegreeBound).trans (a.2 i j)⟩) m) u y (topIdentity_2 hy), fun y hy => f.fl y (topIdentity_2 hy),
    ⟨fun j => of fun i k => ∑ l, pderiv j (Q l) * aeval Q (Ω l i k), fun j i k => totalDegree_finsetSum_le
      (s := Finset.univ) (f := fun l => pderiv j (Q l) * aeval Q (Ω l i k)) fun l _ =>
      (totalDegree_mul _ _).trans ((add_le_add ((pderivLtTotalDegree _ _).trans (dq l)) (aevalLeMul (oneMemPow l i k) dq)).trans (by nlinarith)),
      fun β e1 e2 i k => ?_⟩, ⟨Γ.map (aeval Q), fun i k => (aevalLeMul (g1 i k) dq).trans (by nlinarith), fun y hy =>
      (g2 y (topIdentity_2 hy)).trans (Matrix.ext fun i k => (e y hy _).symm)⟩,
    fun y hy i k => ⟨(f.grImpl y (topIdentity_2 hy) i k).1.trans (g y hy), (f.grImpl y (topIdentity_2 hy) i k).2.trans (g y hy)⟩⟩
  have h0 := e1.self_of_nhds
  have d : ∀ j, DifferentiableAt ℂ (fun u => ψ' (β u) j) 0 := fun j =>
    (((GaloisActionOnPoints.UnivMemAnalyticAtTheory.analyticAtIff_2 K (h _ h0).1).1 ((h _ h0).2.1 j)).differentiableAt.comp 0
      (aevalEqAlgebraMap K (e1.mono fun u hu => (h _ hu).1) e2)).congr_of_eventuallyEq (e1.mono fun u hu => by
        show _ = ψ' (K.pt (K.cd (β u))) j; rw [(K.bij.2 _ (h _ hu).1).2.1])
  have c : ∀ l, deriv (fun u => ψ (β u) l) 0 = ∑ j, deriv (fun u => ψ' (β u) j) 0 * eval (ψ' (β 0)) (pderiv j (Q l)) := fun l =>
    (EventuallyEq.deriv_eq (e1.mono fun u hu => (h _ hu).2.2.1 l)).trans
      (differentialEqAevalAeval (f := fun u => ψ' (β u)) (fun j => (d j).hasDerivAt) (Q l)).deriv
  rw [powBoundInProof β (e1.mono fun u hu => topIdentity_2 hu) e2]
  refine congrArg (fun X : PrimrecConstCondition q => (G (β 0) * X : matrixDim D.n q) i k) (Matrix.ext fun i k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, map_sum, map_mul, e _ h0, c, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
