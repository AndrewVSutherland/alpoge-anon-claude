module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement Real WeierstrassCurve

private lemma qEqK {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma isGloballyMinimal (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : IsGloballyMinimal W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := qEqK (h.pow_right (n := 3)) hΔ.symm hc.symm
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hBaseChangeDistinct_3 : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [hBaseChangeDistinct_3, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hk0Impl)

private lemma naturalRadicalIdentity {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    corollariesInProof_3 W = naturalRadical W.Δ.natAbs := by
  unfold corollariesInProof_3 natAbsPrimeFactors naturalRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have integerInProof_22 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' integerInProof_22 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma jInvEqAlgebraMap (W : WeierstrassCurve ℤ) :
    jInv (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

private lemma logBound_241 : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma logIdentity_185 {k : ℕ} (hk : 1 ≤ k) :
    log (corollariesInProof_108 k : ℝ) = 1800 * log 2 + 13 * log k := by
  have hk0Impl : (k : ℝ) ≠ 0 := by positivity
  rw [corollariesInProof_108, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem baseChangeMap_2 : CorollariesCondition_447 := by
  intro hP hR k hk hG W p hΔ hcop hN hp hPowBound_90
  by_contra hbig
  have hBaseChangeDistinct_2 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have valuationWithZero_4 := hR ℚ (W.baseChange ℚ) p hBaseChangeDistinct_2 hp (by omega) hbig
  obtain ⟨hradImpl, hFinrankIdentity⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← jInvEqAlgebraMap] at hradImpl hFinrankIdentity
  rw [← naturalRadicalIdentity hcop] at hradImpl
  have hLogLeZ := hG W hΔ (isGloballyMinimal W hcop)
  set N := corollariesInProof_3 W
  set j := jInv (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have hValueNonneg_41 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast hPowBound_90
    linarith
  have hMPos : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ hLogLeZ
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have hMeasureLeAdd := log_le_log hMPos hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at hMeasureLeAdd
  have pointsInProof_13 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have hexpImpl : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [hexpImpl, pointsInProof_13] at hMeasureLeAdd
  have h6Impl := logBound_241
  have relIndexInProof_2 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have hk0Impl : 0 ≤ log (k : ℝ) := log_nonneg hk1Impl
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [corollariesInProof_10, Nat.cast_ofNat] at valuationWithZero_4
    linarith [mul_le_mul_of_nonneg_right hValueNonneg_41 hj0]
  have hlt : (corollariesInProof_108 k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold corollariesInProof_108; positivity)) hlt
  rw [logIdentity_185 hk] at this
  exact this.not_ge hB

end Corollaries.WeierstrassCurveBaseChangeTheory
