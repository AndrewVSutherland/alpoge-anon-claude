module
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

open NumberField Module

theorem logFilter_2 (h : NumberFieldIsGaloisCondition_29) :
    NumberFieldIsGaloisCondition_9 := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have hWNeMemFilter : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have hWNotMemFilter : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw hNeInProof hnot =>
    hS w hw hNeInProof (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, hNeInProof⟩))
  have key := h F L (S.filter (· ≠ ⊥)) hWNeMemFilter hWNotMemFilter
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have htower :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hHcoordEachIdentity : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have toConeInProof : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hNumberFieldIdentity_2 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, htower]
    push_cast
    ring
  have hLogIdentity_11 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [hNumberFieldIdentity_2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogLeAdd_2 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [toConeInProof] at key
  push_cast at key
  rw [hLogIdentity_11, toConeInProof]
  push_cast
  have hDerivativeEqNatDegreeDerivative : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hHcoordEachIdentity
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have hexpImpl : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [hexpImpl]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left hLogLeAdd_2 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem logFilter (h₁ : NumberFieldIsGaloisCondition_33) (h₂ : NumberFieldIdealCondition_12)
    (h₃ : NumberFieldIdealCondition_11) (h₄ : NumberFieldIdealCondition_16) (h₅ : ArithmeticAbelianHeightsCondition_145)
    (h₆ : ArithmeticAbelianHeightsCondition_205) (h₇ : ArithmeticAbelianHeightsCondition_156) : NumberFieldIsGaloisCondition_9 :=
  logFilter_2 (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end Arithmetic.AbelianHeights
