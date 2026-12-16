module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.RpowAddOneRpowTwoTheory

theorem yLeExp {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem powEqExp_2 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem powLeExp_2 {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact yLeExp (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem addBound_329 {a₁ A realInProof_101 : ℝ} {K c₀ c : ℕ} (hValueNonneg_48 : 0 < realInProof_101) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈realInProof_101⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + realInProof_101 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈realInProof_101⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have ha1Impl : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have tailInProof_5 : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have hLeCeilIdentity_11 : realInProof_101 ≤ (⌈realInProof_101⌉₊ : ℝ) := Nat.le_ceil _
  have hC0NeDivNeZero : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have hq0Impl : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have hq1Impl : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right ha1Impl hC0NeDivNeZero
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem oneLeLog_26 {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have hOneLeLog : 1 ≤ Real.log x := by
    have expInProof_148 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨hOneLeLog, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) hOneLeLog; linarith⟩

theorem logStrictBound_8 {ϑ M x : ℝ} {n : ℕ} (hValuePos_4 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (e3Impl : M ≤ x ^ ϑ) (e4 : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hn0Impl : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hOneLeLog_2 : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨hn0Impl, e3Impl.trans hn1, hnx, hOneLeLog_2, e4.trans hOneLeLog_2, Real.log_le_log hn0Impl hnx⟩

theorem powEqLog_4 {realInProof_101 : ℝ} {n : ℕ} (hValueNonneg_48 : 0 < realInProof_101) (hn0Impl : (0 : ℝ) < n) (hL : Real.log 10 / realInProof_101 ≤ Real.log n) :
    ((n : ℝ) ^ (-realInProof_101))⁻¹ = (n : ℝ) ^ realInProof_101 ∧ 0 < (n : ℝ) ^ (-realInProof_101) ∧
      Real.log ((n : ℝ) ^ (-realInProof_101))⁻¹ = realInProof_101 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-realInProof_101))⁻¹ ∧ (n : ℝ) ^ (-realInProof_101) ≤ 1 / 10 := by
  have hMulEqMulInvCancel : ((n : ℝ) ^ (-realInProof_101))⁻¹ = (n : ℝ) ^ realInProof_101 := by rw [Real.rpow_neg hn0Impl.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-realInProof_101) := Real.rpow_pos_of_pos hn0Impl _
  have hLogIdentity_49 : Real.log ((n : ℝ) ^ (-realInProof_101))⁻¹ = realInProof_101 * Real.log n := by rw [hMulEqMulInvCancel, Real.log_rpow hn0Impl]
  have hLe_85 : 10 ≤ ((n : ℝ) ^ (-realInProof_101))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-realInProof_101))⁻¹ := by
      rw [hLogIdentity_49]; rw [div_le_iff₀ hValueNonneg_48] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨hMulEqMulInvCancel, hε0, hLogIdentity_49, hLe_85, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem logBound_149 {ε realInProof_101 x : ℝ} {n : ℕ} (hn0Impl : (0 : ℝ) < n) (hε0 : 0 < ε) (hLe_85 : 10 ≤ ε⁻¹)
    (hLogIdentity_49 : Real.log ε⁻¹ = realInProof_101 * Real.log n) (hOneLeLog_2 : 1 ≤ Real.log n) (hx : 16 ≤ x) (hPowBound_109 : ε⁻¹ ≤ x ^ realInProof_101) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * realInProof_101 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * realInProof_101 + 1) := by
  have hx0 : 0 < x := by linarith
  have hInvPosIdentity_8 : 0 < ε⁻¹ := inv_pos.2 hε0
  have hLogFactorial : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hPowEqLeCeil_8 : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have hOneStrictBound_3 : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have hCardBound_13 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨hOneStrictBound_3, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) hn0Impl) (mul_le_mul_of_nonneg_right hCardBound_13 hn0Impl.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos hInvPosIdentity_8 2)).ne' hn0Impl.ne', Real.log_mul (by norm_num) (pow_pos hInvPosIdentity_8 2).ne',
      Real.log_pow, hLogIdentity_49] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * realInProof_101) = (x ^ realInProof_101) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * realInProof_101) := by rw [e];   exact pow_le_pow_left₀ hInvPosIdentity_8.le hPowBound_109 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * realInProof_101) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem logBound_363 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end ArtinLSeries.Base.RpowAddOneRpowTwoTheory
