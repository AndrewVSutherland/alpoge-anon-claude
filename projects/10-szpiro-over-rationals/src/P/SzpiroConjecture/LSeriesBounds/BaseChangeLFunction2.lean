module
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
public import P.SzpiroConjecture.ModularParametrization.IcoIciOneBound

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem maxPos_11 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem maxPos_12 (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : CorollariesCondition_2 W L) (hS : 0 < maxInProof_4 W) :
    0 < starRingEndInProof L ∧ (starRingEndInProof L)⁻¹ ≤ 2 * maxInProof_4 W ^ (1 / 6 : ℝ) := by
  have h := corollariesInProof_81 W L hL
  have hpos : 0 < maxInProof_4 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hlowImpl : 0 < (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hUopenInProof : 0 < starRingEndInProof L := hlowImpl.trans_le h
  refine ⟨hUopenInProof, ?_⟩
  rw [inv_le_comm₀ hUopenInProof (by positivity)]
  calc (2 * maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (maxInProof_4 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ starRingEndInProof L := h

private theorem logBound_578 (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) hM0Impl.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem baseChangeLFunction_2 (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_11) (argumentInProof_24 : CuspFormLogCondition) : WeierstrassCurvePeriodPairCondition_9 := by
  intro W L M f ⟨hΔ, hminImpl, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : PrimeCardZModCondition W a := baseChangeLFunction W hΔ hminImpl
  obtain ⟨c, hc1, hcle, hper⟩ := hCoeffInProof_13 W L M f a hΔ hL hM ha hf
  have ha1Impl : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDle⟩ := icoIci_2 M f a c L hM hc1 ha1Impl hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := maxInProof_4 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := maxPos_11 W hΔ
  obtain ⟨hUopenInProof, hinv⟩ := maxPos_12 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMeasureLeAdd : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hc2Impl : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have hLogIdentity_3 : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact logBound_578 M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : modularGroupOut f ≤ 10 * M * (1 + log M) ^ 4 :=
    argumentInProof_24 M f a hM hf (corollariesCorollariesPrime W a ha)
  have hP0 : 0 ≤ modularGroupOut f := by
    unfold modularGroupOut
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hSecIdentity_2 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hUopenInProof]
    exact hDle
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f * (starRingEndInProof L)⁻¹ := hSecIdentity_2
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end Corollaries
