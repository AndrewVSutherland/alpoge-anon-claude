module
public import P.GaloisPrimeEstimates.DepthMeasures.InlStrictBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory MeasureTheory Set
open scoped ENNReal

def memIcc (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def memIcc_2 (B : ℕ) : ℝ := 1 / (2 * B + 2)

def memIcc_3 (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def maxInProof_47 (B₁ B : ℕ) (μ : ℝ) : ℝ := max (memIcc_3 B - 4 * B * μ / memIcc B₁) 0

def iccLog_2 (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i

def logInProof_9 (B₁ : ℕ) : ℝ := 6 * Real.log (memIcc B₁)

private lemma addIdentity_433 (B₁ : ℕ) : (memIcc B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold memIcc; push_cast; ring

private lemma unfoldLt (B₁ : ℕ) : (0 : ℝ) < memIcc B₁ := by
  rw [addIdentity_433]; positivity

private lemma valuePos_121 (B : ℕ) : 0 < memIcc_2 B := by
  unfold memIcc_2; positivity

private lemma valuePos_284 (B : ℕ) : 0 < memIcc_3 B := by
  unfold memIcc_3; positivity

private lemma hbasisInrUnfoldLe {B : ℕ} (hB : 2 ≤ B) : memIcc_3 B ≤ 7 / 3 := by
  have hbasisInr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold memIcc_3
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma logNonneg_54 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := valuePos_121 B
    linarith

private lemma maxBound_166 (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    maxInProof_47 B₁ B ν ≤ maxInProof_47 B₁ B μ := by
  unfold maxInProof_47
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / memIcc B₁ ≤ 4 * B * ν / memIcc B₁ := by gcongr
  linarith

private lemma infinitePlaceLeC (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma iccLeLog_12 (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (memIcc B₁) := by
  refine (infinitePlaceLeC B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [addIdentity_433]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma depBound_2 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
        pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := valuePos_121 B
  have hValueNonneg_24 : 0 ≤ maxInProof_47 B₁ B μ := le_max_right _ _
  have hSiegelIdentity : maxInProof_47 B₁ B μ ≤ memIcc_3 B := by
    unfold maxInProof_47
    apply max_le _ (valuePos_284 B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / memIcc B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := hbasisInrUnfoldLe hB
  have h1 := pairIdentityLeFractMax hValueNonneg_24 he (inlStrictBound B) i
  have h2 := fractMaxLeMax hValueNonneg_24 he i
  have hMulEqMulNonneg_88 : 0 ≤ 4 * memIcc_2 B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * i) 0 ≤ maxInProof_47 B₁ B μ :=
    max_le (by linarith) hValueNonneg_24
  have h5 : (max (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have h6Impl : 8 * memIcc_2 B * pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * memIcc_2 B)
    linarith
  have differentiableOnEqExp : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h6Impl differentiableOnEqExp

theorem antitoneIccLog_2 (B₁ : ℕ) (μ : ℝ) : Antitone (iccLog_2 B₁ μ) := by
  intro i j hij
  unfold iccLog_2
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitonePairIdentity_2 _ _ _ hij) (logNonneg_54 B)

theorem antitoneGtIccLog (B₁ i : ℕ) : Antitone fun μ : ℝ => iccLog_2 B₁ μ i := by
  intro μ ν hμν
  unfold iccLog_2
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (monotoneGtPairIdentity _ _ (maxBound_166 B₁ B hμν) i) (logNonneg_54 B)

theorem iccLogLeLog {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    iccLog_2 B₁ μ i ≤ logInProof_9 B₁ := by
  unfold iccLog_2 logInProof_9
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
          pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact depBound_2 B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (memIcc B₁) := by
        have := iccLeLog_12 B₁
        linarith

theorem iccLogEqZero_3 {B₁ : ℕ} {μ : ℝ} (hμ : (memIcc B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    iccLog_2 B₁ μ i = 0 := by
  unfold iccLog_2
  apply Finset.sum_eq_zero
  intro B hB
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := unfoldLt B₁
  have hγ : maxInProof_47 B₁ B μ = 0 := by
    unfold maxInProof_47
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / memIcc B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : memIcc_3 B ≤ 4 * (B : ℝ) / 3 := by
      unfold memIcc_3
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, pairIdentityEqZero_3 le_rfl (valuePos_121 B).le]
  simp

theorem iccLogEqZero_2 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (memIcc B₁ : ℝ) / 8 + 2 ≤ i) : iccLog_2 B₁ μ i = 0 := by
  unfold iccLog_2
  apply Finset.sum_eq_zero
  intro B hB
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have htargetInProof : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := unfoldLt B₁
  have he := valuePos_121 B
  have hValueNonneg_24 : 0 ≤ maxInProof_47 B₁ B μ := le_max_right _ _
  have hτ := valuePos_284 B
  have hSiegelIdentity : maxInProof_47 B₁ B μ < memIcc_3 B := by
    unfold maxInProof_47
    have : 0 < 4 * (B : ℝ) * μ / memIcc B₁ := by positivity
    exact max_lt (by linarith) hτ
  have hExpEqBy_14 : maxInProof_47 B₁ B μ / (4 * memIcc_2 B) = maxInProof_47 B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold memIcc_2
    field_simp
    ring
  have hBBound_12 : memIcc_3 B * ((B : ℝ) + 1) = B + 5 := by
    unfold memIcc_3
    field_simp
  have hx : maxInProof_47 B₁ B μ / (4 * memIcc_2 B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [hExpEqBy_14]
    push_cast
    rw [addIdentity_433] at hi
    have : maxInProof_47 B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← hBBound_12]
      exact mul_lt_mul_of_pos_right hSiegelIdentity (by positivity)
    linarith
  have hfix : maxEqLeft (maxInProof_47 B₁ B μ) (memIcc_2 B) ≤ i := by
    unfold maxEqLeft
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [pairIdentityEqZero_6 hValueNonneg_24 he _ hfix]
  simp

end ZeroFreeHalfPlane.DepTauCardDepData
