import P.PointedCurveHeights.CurvesDiscsAndForms.NotInPrime

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl

variable {R : Type} [CommRing R]

theorem algebraMapEqHahnSeries (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem algebraMapIdentity_7 (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [algebraMapEqHahnSeries, HahnSeries.single_zero_mul_eq_smul]

theorem aMembership_4 (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [algebraMapIdentity_7]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem mapMulAlgEquivEq (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [algebraMapIdentity_7, algebraMapIdentity_7, map_mul, AlgEquiv.commutes]

end Arithmetic.MilnorWood.GenusImpl
