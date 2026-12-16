module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem powEqLog_6 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < logInProof_113 x a P ∧ logInProof_113 x a P ≤ 1 / 50 ∧ 2 ≤ artinLSeries_39 x a ∧ 1 ≤ logInProof_78 x a P ∧ logInProof_78 x a P ≤ logInProof_84 x a q₀ P ∧
      (artinLSeries_39 x a : ℝ) * logInProof_113 x a P ≤ 1 / 50 ∧ (artinLSeries_39 x a : ℝ) * logInProof_78 x a P * logInProof_113 x a P = Real.log P ∧
      ((artinLSeries_39 x a * logInProof_84 x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((artinLSeries_39 x a * logInProof_84 x a q₀ P : ℕ) : ℝ) * logInProof_113 x a P) ≤ Z ∧
      h * x ≤ infinitePlaceInProof_12 h x q₀ * Real.exp (((logInProof_84 x a q₀ P : ℝ) - logInProof_78 x a P) * artinLSeries_39 x a * logInProof_113 x a P) ∧
      infinitePlaceInProof_12 h x q₀ * Real.exp (((logInProof_84 x a q₀ P : ℝ) - 1 - logInProof_78 x a P) * artinLSeries_39 x a * logInProof_113 x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh ncardInProof_6 realInProof_31 hxq hZImpl => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have hByIdentity_346 : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hPowIdentity_10 : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have hq0Impl : (0 : ℝ) < q₀ := by linarith
  have primeInProof_32 : (5 : ℝ) ≤ P := by exact_mod_cast ncardInProof_6
  have hPosOfMulPosRightIdentity : (0 : ℝ) < P := by linarith
  have hDepthIdentity : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast realInProof_31
  have hl2Impl := Real.log_two_gt_d9
  norm_num at hl2Impl
  have hLogEqLogLeLog_7 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have toConeInProof : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log hPosOfMulPosRightIdentity hDepthIdentity
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos hq0Impl
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have e3Impl : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos hq0Impl 3)
    rw [Real.log_pow] at this
    simpa using this
  have subNeZero : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos hq0Impl 10)
    rw [Real.log_pow] at this
    simpa using this
  have hExpEqLeCeil_4 : Real.log P * u ≤ (logInProof_78 x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (logInProof_78 x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ logInProof_78 x a P := by
    unfold logInProof_78
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have hPowEqBy_566 : u ^ 2 ≤ (artinLSeries_39 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have hPowEqBy_508 : (artinLSeries_39 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ artinLSeries_39 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold artinLSeries_39
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have realInProof_63 : logInProof_113 x a P = Real.log P / ((artinLSeries_39 x a : ℝ) * logInProof_78 x a P) := rfl
  have hbase : infinitePlaceInProof_12 h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : logInProof_84 x a q₀ P =
      logInProof_78 x a P + ⌈3 * (logInProof_78 x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [realInProof_63, hbase, hK]
  generalize artinLSeries_39 x a = N at hPowEqBy_566 hPowEqBy_508 hN2 ⊢
  generalize logInProof_78 x a P = m at hExpEqLeCeil_4 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = memOfValuationLeOne at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have hLogBound : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hMLeR_2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have inlInr : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hL0Impl : 0 < memOfValuationLeOne := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / memOfValuationLeOne := ⟨_, rfl⟩
  rw [← hydef]
  have hy0 : 0 ≤ y := by
    rw [hydef]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) hL0Impl.le
  have hcyImpl : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hAddEqCeilLtAddOne_4 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at hcyImpl hAddEqCeilLtAddOne_4 ⊢
  have hs0 : 0 < memOfValuationLeOne / m := div_pos hL0Impl hm0
  have hysImpl : y * (memOfValuationLeOne / m) = 3 * Q := by
    rw [hydef, div_mul_div_comm, div_eq_iff (mul_ne_zero hL0Impl.ne' hm0.ne')]
    ring
  have hs : memOfValuationLeOne / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left hByIdentity_346 hL0Impl.le]
  have e6 : (N : ℝ) * (memOfValuationLeOne / (N * m)) = memOfValuationLeOne / m := by
    field_simp
  have hMulEqBy_204 : 3 * Q ≤ (c : ℝ) * (memOfValuationLeOne / m) := by
    rw [← hysImpl]
    exact mul_le_mul_of_nonneg_right hcyImpl hs0.le
  have hcs : (c : ℝ) * (memOfValuationLeOne / m) ≤ 3 * Q + memOfValuationLeOne / m := by
    have h1 := mul_le_mul_of_nonneg_right hAddEqCeilLtAddOne_4.le hs0.le
    rw [add_mul, hysImpl, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (memOfValuationLeOne / m) < 3 * Q := by
    rw [← hysImpl]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have hPowEqOneLePow_70 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← hPowIdentity_10]; exact hZImpl
  have hPowEqDivPos_2 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos hL0Impl (mul_pos inlInr hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos inlInr hm0)]
    linarith [mul_le_mul_of_nonneg_left hByIdentity_346 hL0Impl.le, mul_le_mul_of_nonneg_right hLogBound hm0.le]
  · rw [e6]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have hPowEqPowLtOne_4 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have hMulIdentityEqSqrt : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have hLogBound_46 : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq hByIdentity_346 (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : memOfValuationLeOne * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [hydef, div_le_iff₀ hL0Impl]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * memOfValuationLeOne) h2]
    have hPowEqBy_655 : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul hMulIdentityEqSqrt hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have h6Impl := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (memOfValuationLeOne / (N * m)) = memOfValuationLeOne + c * (memOfValuationLeOne / m) := by
      field_simp
    rw [ex]
    calc Real.exp (memOfValuationLeOne + c * (memOfValuationLeOne / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := subNeZero
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) hPowEqOneLePow_70
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (memOfValuationLeOne / (N * m)) = c * (memOfValuationLeOne / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (memOfValuationLeOne / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← e3Impl]; exact Real.exp_le_exp.2 hMulEqBy_204) hPowEqDivPos_2.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (memOfValuationLeOne / (N * m)) = (c - 1) * (memOfValuationLeOne / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (memOfValuationLeOne / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← e3Impl]; exact Real.exp_lt_exp.2 hc1) hPowEqDivPos_2
      _ = h * x := by field_simp

theorem powBoundInProof_627 {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ logInProof_93 lo P ∧ (P : ℝ) ^ logInProof_93 lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hPosOfMulPosRightIdentity : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have hLogEqBy_2 : 0 < lo ^ 2 := by positivity
  have hvImpl : Real.log (lo ^ 2) / Real.log P ≤ (logInProof_93 lo P : ℝ) := Nat.le_ceil _
  have hv' : (logInProof_93 lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have hpowImpl : Real.log ((P : ℝ) ^ logInProof_93 lo P) = (logInProof_93 lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff hLogEqBy_2 (by positivity), hpowImpl]
    exact (div_le_iff₀ hL).1 hvImpl
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hpowImpl, Real.log_mul hPosOfMulPosRightIdentity.ne' hLogEqBy_2.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end ArtinLSeries.IsGaloisBigOperatorsTheory
