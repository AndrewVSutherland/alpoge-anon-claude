module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2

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

private theorem logLePow_106 (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have expInProof_148 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := logLePow_79 _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [expInProof_148]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem maxPos_6 (hA : WeierstrassCurvePeriodPairCondition_4) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : CorollariesCondition_2 W L) (hS : 0 < maxInProof_4 W) :
    0 < starRingEndInProof L ∧ (starRingEndInProof L)⁻¹ ≤ 2 * maxInProof_4 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < maxInProof_4 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hlowImpl : 0 < (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hUopenInProof : 0 < starRingEndInProof L := hlowImpl.trans_le h
  refine ⟨hUopenInProof, ?_⟩
  rw [inv_le_comm₀ hUopenInProof (by positivity)]
  calc (2 * maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ starRingEndInProof L := h

theorem hCoeffBaseChange : CorollariesCondition_246 := by
  intro c P hCoeffInProof_10 hCoeff hCoeffInProof_13 lKCondition argumentInProof_24 argumentInProof_15 n W L M f ⟨hΔ, hminImpl, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hAddIdentity_8
  set a := (W.baseChange ℚ).LFunction
  have ha : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  obtain ⟨c', hc1, hcle, hper⟩ := hCoeffInProof_13 W L M f a hΔ hL hM ha hf
  have ha1Impl : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDle⟩ := lKCondition M f a c' L hM hc1 ha1Impl hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := maxInProof_4 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := maxPos_2 W hΔ
  obtain ⟨hUopenInProof, hinv⟩ := maxPos_6 argumentInProof_15 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have hc2Impl : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (logLePow_106 n M hM) (sq_nonneg _)
  have hexpImpl : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [hAddIdentity_8]
    push_cast
    field_simp
    ring
  have hP : modularGroupOut f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := argumentInProof_24 (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [hexpImpl] at h
  have hP0 : 0 ≤ modularGroupOut f := by
    unfold modularGroupOut
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hPowEqRpowNonneg_3 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add hMPos]; ring_nf
  have hSecIdentity_2 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hUopenInProof]
    exact hDle
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := hSecIdentity_2
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [hPowEqRpowNonneg_3]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold corollariesInProof_168
      push_cast
      ring

end Corollaries
