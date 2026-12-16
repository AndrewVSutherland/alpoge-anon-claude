module
public import P.DiophantineApplications.PolynomialValueRadicals.ALePadicValNat
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem logBound_508 {a : ℕ} (ha : a ≠ 0) :
    Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 := by
  have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h1 : Stirling.stirlingSeq a ≤ Real.exp 1 / √2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    simpa using h
  have hpos : 0 < √(2 * a : ℝ) * (a / Real.exp 1) ^ a := by positivity
  have h2 : (a.factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a) := by
    rw [Stirling.stirlingSeq, div_le_iff₀ hpos] at h1
    exact h1
  have h3 : Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a)
      = Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  calc Real.log (a.factorial : ℝ)
      ≤ Real.log (Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a) :=
        Real.log_le_log (by positivity) (by rw [← h3]; exact h2)
    _ = 1 + Real.log a / 2 + a * (Real.log a - 1) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hBMembershipEqLtOfLtOfLe.le,
          Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp]
    _ = _ := by ring

private theorem addLePow_157 {m : ℕ} (hm : 10 ≤ m) :
    7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

private theorem logLePadicValNat_3 {a b : ℕ} (ha : 1024 ≤ a) (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have ha0 : a ≠ 0 := by omega
  have hm : 10 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hle : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  have hk := aLePadicValNat a
  set m := Nat.log 2 a
  set k := padicValNat 2 a.factorial
  have aevalEqEvalEval : 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 * a :=
    calc 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := addLePow_157 hm
      _ = 2 * 2 ^ m := by ring
      _ ≤ 2 * a := by omega
  have hAevalIdentity_75 : (7 * (2 * m + 3) * (m + 1) + 20 : ℝ) ≤ 2 * a := by exact_mod_cast aevalEqEvalEval
  have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hValueEqZero_15 : (a : ℝ) ≤ k + m + 1 := by exact_mod_cast hk
  have hl2Impl := Real.log_two_lt_d9
  have hLogEqLogNonneg := Real.log_two_gt_d9
  have hMultiplicityEqBy : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hLogEqBy_205 : Real.log a < (m + 1) * Real.log 2 := by
    have h : (a : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hlt
    calc Real.log a < Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_lt_log hBMembershipEqLtOfLtOfLe h
      _ = (m + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hLogEqBy_293 : (m : ℝ) * Real.log 2 ≤ Real.log a := by
    have h : ((2 : ℝ) ^ m) ≤ a := by exact_mod_cast hle
    calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log a := Real.log_le_log (by positivity) h
  have h10Impl : (10 : ℝ) * Real.log 2 ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_right hMultiplicityEqBy (by linarith)
  have hℓ : 9 / 10 ≤ Real.log a := by linarith
  have hm1 : (m + 1) * Real.log 2 ≤ (m + 1) * (7 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hLogIdentity_343 : Real.log a ≤ 7 / 10 * (m + 1) := by linarith
  have hkeyImpl : (m + 3 / 2) * Real.log a ≤ (m + 3 / 2) * (7 / 10 * (m + 1)) :=
    mul_le_mul_of_nonneg_left hLogIdentity_343 (by positivity)
  have hL : Real.log a ≤ Real.log b := Real.log_le_log hBMembershipEqLtOfLtOfLe (by exact_mod_cast hab)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        logBound_508 ha0
    _ ≤ (a - m - 1) * (Real.log a - 9 / 10) := by nlinarith
    _ ≤ k * (Real.log a - 9 / 10) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ k * (Real.log b - 9 / 10) := mul_le_mul_of_nonneg_left (by linarith) hk0Impl


theorem logLePadicValNat {b : ℕ} (hb : 2 ^ 11000 ≤ b) {a : ℕ} (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  have hB : (7201 : ℝ) ≤ Real.log b := by
    have finiteIndexInProof_16 : ((2 : ℝ) ^ 11000) ≤ b := by exact_mod_cast hb
    calc (7201 : ℝ) ≤ 11000 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 11000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log b := Real.log_le_log (by positivity) finiteIndexInProof_16
  rcases le_or_gt 1024 a with ha | ha
  · exact logLePadicValNat_3 ha hab
  rcases le_or_gt a 1 with ha1Impl | ha1Impl
  · rw [Nat.factorial_eq_one.mpr ha1Impl]
    simp
  have ha0 : a ≠ 0 := by omega
  have hk : 1 ≤ padicValNat 2 a.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero a) (Nat.dvd_factorial (by norm_num) ha1Impl)
  have hValueEqZero_15 : (1 : ℝ) ≤ padicValNat 2 a.factorial := by exact_mod_cast hk
  have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have haR : (a : ℝ) ≤ 1024 := by exact_mod_cast ha.le
  have hValueNonneg_25 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha1Impl.le)
  have hℓ : Real.log a ≤ 7 := by
    have h : (a : ℝ) < 2 ^ 10 := by norm_num; exact_mod_cast ha
    have h' : Real.log a < 10 * Real.log 2 := by
      calc Real.log a < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log hBMembershipEqLtOfLtOfLe h
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  have hprodImpl : (a : ℝ) * Real.log a ≤ 1024 * 7 := mul_le_mul haR hℓ hValueNonneg_25 (by norm_num)
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        logBound_508 ha0
    _ ≤ Real.log b - 9 / 10 := by linarith
    _ ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) :=
        le_mul_of_one_le_left (by linarith) hValueEqZero_15

end Corollaries
