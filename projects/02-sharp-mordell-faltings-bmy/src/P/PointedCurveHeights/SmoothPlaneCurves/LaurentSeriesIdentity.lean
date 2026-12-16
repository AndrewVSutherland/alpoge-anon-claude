import Mathlib

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.CoeffMulLeftCoeffMulRightTheory

variable {R : Type} [CommRing R]

private lemma laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def hahnSeriesSingle_7 (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma coeffIdentity_276 (f : R⸨X⸩) (n : ℤ) : (hahnSeriesSingle_7 f).coeff n = (n : R) * f.coeff n := by
  rw [hahnSeriesSingle_7, HahnSeries.coeff_single_mul, one_mul, laurentSeriesEqCoeff]
  simp

private lemma supportInclusion_6 (f : R⸨X⸩) : (hahnSeriesSingle_7 f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeffIdentity_276, h, mul_zero]

private lemma mulEqAdd_109 (f g : R⸨X⸩) : hahnSeriesSingle_7 (f * g) = hahnSeriesSingle_7 f * g + f * hahnSeriesSingle_7 g := by
  ext n
  rw [HahnSeries.coeff_add, coeffIdentity_276,
    HahnSeries.coeff_mul_left' f.isPWO_support (supportInclusion_6 f),
    HahnSeries.coeff_mul_right' g.isPWO_support (supportInclusion_6 g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ijImpl hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeffIdentity_276, coeffIdentity_276, ← hij.2.2]
  push_cast
  ring

private lemma laurentSeriesEqHahnSeries (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * hahnSeriesSingle_7 f := by
  rw [hahnSeriesSingle_7, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurentSeriesIdentity (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [laurentSeriesEqHahnSeries (f * g), mulEqAdd_109, laurentSeriesEqHahnSeries f, laurentSeriesEqHahnSeries g]
  ring

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.CoeffMulLeftCoeffMulRightTheory
