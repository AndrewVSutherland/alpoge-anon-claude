module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma numberFieldLeAdd_2 (D : ℕ) (hD : 1 ≤ D) :
    (2 : ℝ) ^ NumberField.hermiteTheorem.rankOfDiscrBdd D ≤ 2 + 9 / 4 * D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set n := Nat.floor (Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4)) with hn
  have hLogEqLogPos : 0 ≤ Real.log ((9 / 4 : ℝ) * D) := Real.log_nonneg (by linarith)
  have h2 : Real.log 2 ≤ Real.log (3 * π / 4) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ^ n ≤ 9 / 4 * D := by
    have hq : 0 ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4) :=
      div_nonneg hLogEqLogPos (by linarith)
    have h1 : (n : ℝ) ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log 2 :=
      (Nat.floor_le hq).trans (div_le_div_of_nonneg_left hLogEqLogPos hl2Impl h2)
    have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((9 / 4 : ℝ) * D) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ hl2Impl).mp h1
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
  show (2 : ℝ) ^ max 1 n ≤ 2 + 9 / 4 * D
  rcases le_total 1 n with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, pow_one]
    have : (0 : ℝ) ≤ D := by positivity
    linarith

private lemma oneLePow_42 (D : ℕ) (E : ℝ) (hE : 1 ≤ E) (hDE : (D : ℝ) ≤ E) :
    1 ≤ sqrtNumberField D ∧ sqrtNumberField D ≤ 7 * E ^ 2 := by
  set b : ℝ := (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) with hb
  have hb' : b = Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1 := by
    simp [hb, NumberField.hermiteTheorem.boundOfDiscBdd]
  have hb0Impl : 0 ≤ b := by rw [hb']; positivity
  have hE2Impl : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMulEqLeMulOfOneLeLeft_4 : b ≤ 6 * E ^ 2 := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · rw [hb', h0, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_add]
      linarith
    · have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hpos
      have hr := numberFieldLeAdd_2            D hpos
      have hsq : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h0 : (0 : ℝ) ≤ 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D := by positivity
      rw [hb']
      calc Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1
          ≤ D * (2 + 9 / 4 * D) + 1 := by gcongr
        _ ≤ 6 * (D : ℝ) ^ 2 := by nlinarith
        _ ≤ 6 * E ^ 2 := by gcongr
  refine ⟨?_, ?_⟩
  · unfold sqrtNumberField
    rw [← hb]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · unfold sqrtNumberField
    rw [← hb]
    calc Real.sqrt (1 + b ^ 2) ≤ 1 + b := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      _ ≤ 7 * E ^ 2 := by linarith

private lemma logBound_475 : Real.log 144 ≤ 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8Impl : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h8Impl]
  have := pow_le_pow_left₀ (by norm_num) h2 8
  linarith [show (144 : ℝ) ≤ 2 ^ 8 by norm_num]
theorem logLeMax_6 (d D d' D' : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hd' : 1 ≤ d') (hdd : d' ≤ 4 * d) (hDD : (D' : ℝ) ≤ (D : ℝ) ^ 4 * 144 ^ d) (hh : 0 ≤ h) :
    (primeFactorsInProof_2 d' (8 * d' * (h + 9) + d' ^ 2 * Real.log (2 * sqrtNumberField D'))
      (sqrtNumberField D') : ℝ) ≤ maxInProof_11 d D h := by
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hHdIdentity_2 : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
  have hMulIdentity_361 : (d' : ℝ) ≤ 4 * d := by exact_mod_cast hdd
  have hPowEqOneLePow_7 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
  set E : ℝ := (D : ℝ) ^ 4 * 144 ^ d with hE
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ (by norm_num))
  have hE2Impl : E ^ 2 = (144 : ℝ) ^ (2 * d) * (D : ℝ) ^ 8 := by
    rw [hE, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]; ring
  obtain ⟨hB1, sumFinsuppEquivProdFinsuppInProof_2⟩ := oneLePow_42 D' E hE1 hDD
  generalize sqrtNumberField D' = B at hB1 sumFinsuppEquivProdFinsuppInProof_2 ⊢
  set a : ℝ := h + 1 with ha
  have ha1Impl : 1 ≤ a := by linarith
  have hLogNonneg : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hLogBound_43 : Real.log (2 * B) ≤ 26 * ((d : ℝ) * D) := by
    have h2B : 2 * B ≤ (144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8 := by
      have e : (144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8 = 144 * E ^ 2 := by rw [hE2Impl, pow_succ]; ring
      have : (0 : ℝ) ≤ E ^ 2 := by positivity
      linarith
    have hDl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D by linarith)
    have h1 := mul_le_mul_of_nonneg_left logBound_475 (show (0 : ℝ) ≤ 2 * d + 1 by positivity)
    calc Real.log (2 * B) ≤ Real.log ((144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8) :=
          Real.log_le_log (by linarith) h2B
      _ = (2 * d + 1) * Real.log 144 + 8 * Real.log D := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
      _ ≤ 26 * ((d : ℝ) * D) := by
          have p1 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right (by positivity) hD1
          have p2 : (D : ℝ) ≤ d * D := le_mul_of_one_le_left (by positivity) hd1Impl
          linarith
  set S : ℝ := 8 * d' * (h + 9) + d' ^ 2 * Real.log (2 * B) with hS
  have hS0 : 0 ≤ S := by positivity
  have hDBound : (1 : ℝ) ≤ (d : ℝ) ^ 2 * D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Impl) hD1
  have hSLeMul : S ≤ 704 * ((d : ℝ) ^ 3 * D * a) := by
    have e1 : 8 * (d' : ℝ) * (h + 9) ≤ 288 * ((d : ℝ) * a) := by
      have := mul_le_mul hMulIdentity_361 (show h + 9 ≤ 9 * a by linarith) (by positivity) (by positivity)
      linarith
    have e2 : (d : ℝ) * a ≤ (d : ℝ) ^ 3 * D * a := by
      have : (d : ℝ) * 1 ≤ (d : ℝ) * ((d : ℝ) ^ 2 * D) := mul_le_mul_of_nonneg_left hDBound (by positivity)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ a by linarith)
      linarith
    have e3Impl : (d' : ℝ) ^ 2 ≤ 16 * (d : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hMulIdentity_361 2
      linarith
    have e4 : (d' : ℝ) ^ 2 * Real.log (2 * B) ≤ 16 * (d : ℝ) ^ 2 * (26 * ((d : ℝ) * D)) :=
      mul_le_mul e3Impl hLogBound_43 hLogNonneg (by positivity)
    have e5 : (d : ℝ) ^ 3 * D ≤ (d : ℝ) ^ 3 * D * a := le_mul_of_one_le_right (by positivity) ha1Impl
    linarith
  set Q : ℝ := (d : ℝ) ^ 7 * 144 ^ (2 * d) * (D : ℝ) ^ 8 * a ^ 2 with hQ
  have hFinrankEqLeSelfPow : (1 : ℝ) ≤ (d : ℝ) ^ 7 := one_le_pow₀ hd1Impl
  have hPowEqOneLePow_8 : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hD1
  have ha2Impl : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1Impl
  have hQ1Impl : 1 ≤ Q := by
    have := one_le_mul_of_one_le_of_one_le hFinrankEqLeSelfPow hPowEqOneLePow_7
    have := one_le_mul_of_one_le_of_one_le this hPowEqOneLePow_8
    exact one_le_mul_of_one_le_of_one_le this ha2Impl
  have hS2 : 1000 * (d' : ℝ) * S ^ 2 ≤ 2 * 10 ^ 9 * Q := by
    have f1 : S ^ 2 ≤ (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 := pow_le_pow_left₀ hS0 hSLeMul 2
    have f2 : 1000 * (d' : ℝ) * S ^ 2 ≤ 4000 * (d : ℝ) * (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 :=
      mul_le_mul (by linarith) f1 (by positivity) (by positivity)
    have f3Impl : (D : ℝ) ^ 2 ≤ 144 ^ (2 * d) * (D : ℝ) ^ 8 := by
      have : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 8 := pow_le_pow_right₀ hD1 (by norm_num)
      have := mul_le_mul_of_nonneg_right hPowEqOneLePow_7 (show (0 : ℝ) ≤ (D : ℝ) ^ 8 by positivity)
      linarith
    have f4 : (d : ℝ) ^ 7 * a ^ 2 * (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left f3Impl (by positivity)
    have f5 : 4000 * (d : ℝ) * (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 =
        1982464000 * ((d : ℝ) ^ 7 * a ^ 2 * (D : ℝ) ^ 2) := by ring
    have pairIdentity_2 : Q = (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) := by rw [hQ]; ring
    linarith
  have hIsCoprimeEqOfMulLeftRight : 2 * B + 1 ≤ 15 * Q := by
    have g1 : (144 : ℝ) ^ (2 * d) * (D : ℝ) ^ 8 ≤ Q := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 7 * a ^ 2 := one_le_mul_of_one_le_of_one_le hFinrankEqLeSelfPow ha2Impl
      have e : Q = (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) := by rw [hQ]; ring
      rw [e]
      exact le_mul_of_one_le_left (by positivity) this
    have : E ^ 2 ≤ Q := hE2Impl ▸ g1
    linarith
  have hy0 : 0 ≤ 1000 * (d' : ℝ) * S ^ 2 + 2 * B := by positivity
  have hc := Nat.ceil_lt_add_one hy0
  set Y : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hY
  have hMulLeAlgebraicNumbers : Y = 10 ^ 12 * 2 ^ d * Q := by rw [hY, hQ, ha]; ring
  have h2InProof_3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hMulIdentity_19 : 10 ^ 12 * Q ≤ Y := by
    rw [hMulLeAlgebraicNumbers]
    have := mul_le_mul_of_nonneg_right h2InProof_3 (show (0 : ℝ) ≤ 10 ^ 12 * Q by positivity)
    linarith
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hbase : (3 * (⌈1000 * (d' : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ≤ Y := by
    linarith
  unfold primeFactorsInProof_2 maxInProof_11
  rw [← hY]
  push_cast
  calc (3 * (⌈1000 * (d' : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ^ d' ≤ Y ^ d' :=
        pow_le_pow_left₀ (by positivity) hbase d'
    _ ≤ Y ^ (4 * d) := pow_le_pow_right₀ hHahnSeriesIdentity hdd

end Corollaries
