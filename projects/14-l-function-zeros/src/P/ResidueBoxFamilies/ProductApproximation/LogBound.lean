module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier.LeSubOfAddLeOneSubInvLeLogOfPosTheory

theorem logBound_13 {β logBound_706 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (hValuePos_48 : 0 < logBound_706)
    (hPL : 3 * |B| + |C'| + logBound_706 + 300 / β + 30 ≤ Real.log x) (frameInProof_5 : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (hEqBound_3 : eq₁ ≤ eq) (realInProof_159 : (eq : ℝ) - eq₁ ≤ logBound_706 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (logBound_706 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have hb0Impl : 0 ≤ 300 / β := by positivity
  have hOneLePow := abs_nonneg B
  have arithmeticSubmoduleMatrix_87 := abs_nonneg C'
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0Impl : (0 : ℝ) ≤ n := by linarith
  have hFinrankLinearMap : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hG0Impl : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have hCastNonnegIdentity_4 : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) hn0Impl
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left frameInProof_5 hn0Impl
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left frameInProof_5 hL0Impl.le) hn0Impl
  have e3Impl : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left frameInProof_5 (by positivity)) hn0Impl
  have logInProof_151 : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ hn0Impl
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hL0Impl.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hL0Impl.le) hn0Impl
  have hMulEqMulLeMulOfNonnegLeft_19 : (n : ℝ) * logBound_706 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) hn0Impl
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hLogEqMulLeMulOfNonnegLeft_13 : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left hln2 hCastNonnegIdentity_4
  have ha : 3 * (n : ℝ) * Real.log Y + (logBound_706 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have hOneLeMul_4 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) hFinrankLinearMap hr0 (by positivity)
  have hnCImpl : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hL0Impl.le) hn0Impl
  have hRealEqTrue : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have hnatImpl : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast hRealEqTrue
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) hnatImpl
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le hnatImpl
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hln2 hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end ArtinLSeries.CutOutInWeightImpl.PostCarrier.LeSubOfAddLeOneSubInvLeLogOfPosTheory
