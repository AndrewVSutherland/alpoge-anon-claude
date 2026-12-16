module
public import P.FaltingsHeightBounds.ThetaAffineCharts.NumberFieldLogCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

open NumberField Module

theorem htowerNumberField : NumberFieldLogCondition_23 := by
  intro F L _ _ _ _ _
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
  have hLogBound_38 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have hDerivativeEqNatDegreeDerivative : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hHcoordEachIdentity
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [hLogIdentity_11, toConeInProof]
  push_cast
  rw [div_le_div_iff₀ hDerivativeEqNatDegreeDerivative (mul_pos hDerivativeEqNatDegreeDerivative hn')]
  nlinarith [mul_nonneg hLogBound_38 hDerivativeEqNatDegreeDerivative.le]

end Arithmetic.AbelianHeights
