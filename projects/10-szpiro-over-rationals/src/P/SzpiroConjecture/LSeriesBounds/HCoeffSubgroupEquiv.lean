module
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem maxPos_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have h6Impl : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have ofNatCond : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have dvdRflAlg : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm h6Impl (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [ofNatCond, dvdRflAlg, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem logLePow_79 (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound_9 : (0 : ℝ) ≤ 2 * M := by positivity
  have hLogNonneg : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div hMBound_9 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hLogNonneg hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast hMBound_9]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem maxPos_6 (hA : WeierstrassCurvePeriodPairCondition_4) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : CorollariesCondition_2 W L) (hS : 0 < maxInProof_4 W) :
    0 < starRingEndInProof L ∧ (starRingEndInProof L)⁻¹ ≤ 2 * maxInProof_4 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have hlowImpl : 0 < (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hUopenInProof : 0 < starRingEndInProof L := hlowImpl.trans_le h
  refine ⟨hUopenInProof, ?_⟩
  rw [inv_le_comm₀ hUopenInProof (by positivity)]
  calc (2 * maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ starRingEndInProof L := h

theorem hCoeffSubgroupEquiv : CorollariesCondition_391 := by
  intro hCoeffInProof_10 hCoeff hCoeffInProof_13 lKCondition argumentInProof_24 argumentInProof_15 δ hδ
  obtain ⟨subgroupEquiv_3, hCm⟩ := hCoeffInProof_13
  obtain ⟨affineHeightIdeal, hAddIdentity_11⟩ := argumentInProof_24 (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (subgroupEquiv_3 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max affineHeightIdeal 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, hminImpl, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  obtain ⟨c, hc1, hcle, hper⟩ := hCm W L M f a hΔ hL hM ha hf
  have ha1Impl : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDle⟩ := lKCondition M f a c L hM hc1 ha1Impl hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := maxPos_2 W hΔ
  obtain ⟨hUopenInProof, hinv⟩ := maxPos_6 argumentInProof_15 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hc2Impl : (c : ℝ) ^ 2 ≤ subgroupEquiv_3 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (subgroupEquiv_3 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = subgroupEquiv_3 ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (logLePow_79 δ hδ M hM) (sq_nonneg _)
  have hP : modularGroupOut f ≤ max affineHeightIdeal 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (hAddIdentity_11 M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ modularGroupOut f := by
    unfold modularGroupOut
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hPowEqRpowNonneg_3 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add hMPos]; ring_nf
  have hSecIdentity_2 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hUopenInProof]
    exact hDle
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := hSecIdentity_2
    _ ≤ 4 * π ^ 2 * (subgroupEquiv_3 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max affineHeightIdeal 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (subgroupEquiv_3 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max affineHeightIdeal 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [hPowEqRpowNonneg_3]

end Corollaries
