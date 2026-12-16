import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open Arithmetic.V PowerSeries

namespace Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory

variable {K E : Type} [Field K] [Field E]

private def subringLaurentSeries_3 (z : PointImpl K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def constantCoeffPowerSeries_2 (z : PointImpl K E) : subringLaurentSeries_3 z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def pointLaurentSeries_2 (z : PointImpl K E) : PointImpl (LaurentSeries K) E :=
  ⟨subringLaurentSeries_3 z, constantCoeffPowerSeries_2 z⟩

private theorem laurentSeriesEqConstantCoeff (z : PointImpl K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (pointLaurentSeries_2 z).A ∧
      (pointLaurentSeries_2 z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (pointLaurentSeries_2 z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [PointImpl.val, hmem, hp, ↓reduceDIte]
  change constantCoeffPowerSeries_2 z ⟨_, hmem⟩ = _
  simp only [constantCoeffPowerSeries_2, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem valueEqZero_2 (z : PointImpl K E) : z.val 0 = 0 := by
  simp only [PointImpl.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem laurentSeriesEqPowerSeries (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem laurentSeriesMembership_5 (z : PointImpl K E) (hz : ArithmeticCondition_4 z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (pointLaurentSeries_2 z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (pointLaurentSeries_2 z).A ∧
        (pointLaurentSeries_2 z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (laurentSeriesEqConstantCoeff z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [laurentSeriesEqPowerSeries p hc]
  refine ⟨(laurentSeriesEqConstantCoeff z _ hinv).1, ?_⟩
  rw [(laurentSeriesEqConstantCoeff z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem powerSeriesIdentity_39 (z : PointImpl K E) (hz : ArithmeticCondition_4 z) :
    ∃ z' : PointImpl (LaurentSeries K) E, ArithmeticCondition_4 z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨pointLaurentSeries_2 z, fun x => ?_, fun p hp => laurentSeriesEqConstantCoeff z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact laurentSeriesMembership_5 z hz p
  by_cases hq0Impl : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [hq0Impl]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(laurentSeriesEqConstantCoeff z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (laurentSeriesEqConstantCoeff z q hmem).2, hq0Impl, valueEqZero_2]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact laurentSeriesEqPowerSeries q hq0Impl
    rw [hx]
    exact laurentSeriesMembership_5 z hz _

end Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory
