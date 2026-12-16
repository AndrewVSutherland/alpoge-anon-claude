import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem groundCondition_12 : GroundCondition_30 := by
  intro submoduleCompletion K grImpl L Ω F _ _ _ _ _ _ t ht X b S M hP n hn q hq
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have hM := K.fill L Ω F t ht X b S M hP
  have one : ∀ q ∈ X.R n 0, (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) → ∀ w z, ContinuousOnPtsCondition b.1 w z → w (q / X.D z ^ n) ≤ 1 := by
    intro q hq hvImpl w z hw
    obtain ⟨β, hβ⟩ := hP.centre w hw.algebraMapIdentity_27
    obtain ⟨a1, a2, a3, -⟩ := grImpl L Ω F t ht X b S M hP β n q
    have h1 := hβ _ ⟨fun x hx => (eq_or_ne q 0).imp (fun h => by rw [h, zero_mul]) fun h => by
      have := (x.valuationIdentityIff h).1 ((coeffIff_2 cl).1 hq x)
      rw [a3 h x hx]
      simpa [neg_le_iff_add_nonneg] using this, a1 ▸ hvImpl _, a2 ▸ hvImpl _⟩
    have g0Impl : M.gen X β ≠ 0 := fun h => by simpa [h, EtaleCoordinates.mvPolynomialEqEval_2] using (K.rangeEqTop L Ω F t ht X b S M hP β).2.1
    have h2 : w ((M.gen X β)⁻¹ / X.D z) ≤ 1 := by
      have := ((K.localInProof_2 L Ω F t ht X b).1 w z hw).2 (M.par β)
      rw [EtaleCoordinates.gen, inv_div, div_right_comm, map_div₀]
      split_ifs
      · exact div_le_one_of_le₀ this (by simp)
      · simpa using this.trans (hβ _ (hP.par β).1)
    rw [show q / X.D z ^ n = q * M.gen X β ^ n * ((M.gen X β)⁻¹ / X.D z) ^ n by
      rw [mul_assoc, ← mul_zpow, ← mul_div_assoc, mul_inv_cancel₀ g0Impl, one_div, inv_zpow, div_eq_mul_inv],
      map_mul, map_zpow₀]
    exact mul_le_one' h1 (by lift n to ℕ using hn; rw [zpow_natCast]; exact pow_le_one' h2 _)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.mvPolynomialEqEval_2 X n i q
  have up : ∀ w z, ContinuousOnPtsCondition b.1 w z → w (q / X.D z ^ n) ≤ M.mvPolynomialEqEval_2 X n i q := fun w z hw => by
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
    by_cases c0 : c = 0
    · have : q = 0 := by
        simpa [zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2] using
          (map_eq_zero _).1 (hc.trans (by rw [c0, map_zero]))
      simp [this]
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := one _ (Submodule.smul_mem _ c⁻¹ hq) (fun j => by
      rw [mulIdentity_170 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc]
      exact (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X n i q) (Finset.mem_univ j)).trans hi.le) w z hw
    rwa [smul_div_assoc, hw.mulIdentity_192, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc] at this
  have e : sSupInProof X n b.1 q = M.mvPolynomialEqEval_2 X n i q := IsGreatest.csSup_eq
    ⟨⟨_, _, (K.vertex L Ω F t ht X b S M hP i).2.1, rfl⟩, by rintro _ ⟨w, z, hw, rfl⟩; exact up w z hw⟩
  exact ⟨e ▸ up, e.trans hi.symm⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
