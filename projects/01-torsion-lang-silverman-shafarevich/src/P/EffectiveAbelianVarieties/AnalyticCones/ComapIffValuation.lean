import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMem
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData.FullCondition

open NumberField AlgebraicNumberSetting IsDedekindDomain WithZero
variable {K : snocLast} [NumberField K] {w : MatrixSubmoduleArithmeticAction K}

theorem algebraMapEqW_3 (E : RankMatrixCondition w) : PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuationLeMul_2 (E : RankMatrixCondition w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := PadicAlgClNormedFieldTheory.valuationIffNorm_2 (E.e.comp (algebraMap K AlgebraicNumbers)) (z := a)
  rwa [algebraMapEqW_3] at this

theorem comapIffValuation_14 (E : RankMatrixCondition w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := valuationLeMul_2 E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end AllData.FullCondition
