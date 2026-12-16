import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.MvPolynomialEqAeval

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.SubringContainsSpecialLinear
open SiegelModularVarieties MvPolynomial

theorem univInProof_25 (k1Impl : F.submoduleMatrix_9) (k2Impl : F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : F.ModelClosedConditionCondition) (minpolyIdentity : CharZeroCardCondition) {g M ω R : ℕ} {𝒯} {W : Set (Pt g)} (lv : MatrixZModCondition g M 𝒯)
    (hR : ContainsSpecialLinearImpl R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M W) ω W) :
    MvPolynomialEvalCondition_9 Set.univ M (iteratedTower 11 R) W := by
  classical
  have finsuppAntidiagIffDegree := minpolyIdentity g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ pNeEval g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((k2Impl _ _ _ _ _ finsuppAntidiagIffDegree).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have autInProof : zilberPinkConjectureEqToL M W = _ := (kroneckerMapEqTrace _ _ _ _ _ finsuppAntidiagIffDegree).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := k1Impl _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 autInProof.le
  rw [← autInProof] at a2
  have N : Fintype.card (toLexInProof g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, spanBound M τ c₀ ≠ 0 → aeval (F.totalDegreeEqAeval (spanBound M) c₀ τ) P = 0) → P ∈ F.existsDifferentiableOnMetric (spanBound M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.existsDifferentiableOnMetric (spanBound M) c₀ W = 𝔭 at pr hz hj mem
  generalize zilberPinkConjectureEqToL M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | SubfieldWittVectorCondition Set.univ (iteratedTower 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f pairIdentity d hf => by_contra fun xEqZero => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', b1Impl, b2Impl, b3Impl⟩ := X.mvPolynomialEqAeval_15 (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.totalDegreeEqAeval, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, prodEqMul⟩, -⟩, primrecGtPair⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, prodEqMul.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.aevalIdentity_33 prodEqMul (spanBound M τ c₀)⁻¹ (spanBound M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (spanBound M τ ∘ _) P = 0 from primrecGtPair τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (finsuppAntidiagIffDegree.ne τ h.1) hf ((ev f).2 pairIdentity) xEqZero
  refine b3Impl (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), b1Impl⟩, fun _ => trivial⟩, (ev f').1 b2Impl⟩)
  have analyticAtInProof : ∀ i, Le i R R := fun _ => .subInProof_2 le_rfl
  have lamIdentity : ∀ i, Le i R (Fintype.card (toLexInProof g M)) := fun _ => .subInProof_2 N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.subInProof_2 (a2.trans N)) .ackBound
  have l2Impl : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .ackBound
  exact ((l2Impl 8).mul (((analyticAtInProof 7).pow (lamIdentity 7)).mul ((Le.add (((l2Impl 2).mul ((l2Impl 1).mul .ackBound)).mul ((lamIdentity 4).mul (analyticAtInProof 4))) .ackBound).pow
    (l1 6))))

theorem univInProof_3 (k1Impl : F.submoduleMatrix_9) (k2Impl : F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : F.ModelClosedConditionCondition) (minpolyIdentity : CharZeroCardCondition) : SubringContainsSpecialLinear := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := univInProof_25 k1Impl k2Impl kroneckerMapEqTrace minpolyIdentity lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, integralBoundEqMin hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end SiegelOptimalBounds.U.SubringContainsSpecialLinear
