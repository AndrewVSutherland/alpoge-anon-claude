module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesPeriodic
public import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesEqModularForm
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries3
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesMemSubring2
public import P.EllipticGaloisImages.TorsionQExpansions.SubringEqPow2

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma powerSeriesMembership_4 {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma powerSeriesMemS {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem powerSeriesEqPow (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ subringInProof_6 p) ∧
      HasSumPowerSeriesCondition p (2 * p) (fun τ => (p : ℂ) ^ 24 * periodPair_9 p a b τ) β ∧
      y ∈ subringInProof_6 p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (outInProof p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with submoduleInProof_696
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := powerSeries_2 p a - powerSeries_2 p b with discrInProof_5
  obtain ⟨d, hd0Impl, hd⟩ := powerSeriesEqModularForm p hp
  set ddImpl := PowerSeries.map (Int.castRingHom ℂ) d with powerSeriesCastRingHom_2
  have hS := ((powerSeries_5 p a ha).intermediateFieldGt (powerSeries_5 p b hb)).algebraMapInProof_6 ((p : ℂ) ^ 2 / c)
  have hSeq : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * powerSeries_2 p a - PowerSeries.C c * powerSeries_2 p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [discrInProof_5, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [hSeq] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (ddImpl * ddImpl), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := subringEqPow p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have hCoeffNeHlead : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have hPowerSeriesIdentity_4 : PowerSeries.constantCoeff ddImpl = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesCastRingHom_2, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hd0Impl, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (ddImpl * ddImpl) with circleMapInProof_7
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (ddImpl * ddImpl) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', circleMapInProof_7]
    ring
  have hPowerSeriesIdentity_12 : ddImpl ∈ (PowerSeries.map (subringInProof_6 p).subtype).range :=
    powerSeriesMembership_4 fun n => by
      rw [powerSeriesCastRingHom_2, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have hPowerSeriesIdentity_13 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (subringInProof_6 p).subtype).range :=
    powerSeriesMembership_4 fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact powerSeriesMemSubring_2 p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    powerSeriesMemS (mul_mem (pow_mem hPowerSeriesIdentity_13 12) (mul_mem hPowerSeriesIdentity_12 hPowerSeriesIdentity_12)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [periodPair_9, periodPairEqModularForm, submoduleInProof_696]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, circleMapInProof_7]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, hPowerSeriesIdentity_4, mul_one, ← hCoeffNeHlead]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end Corollaries.GenElimCondition
