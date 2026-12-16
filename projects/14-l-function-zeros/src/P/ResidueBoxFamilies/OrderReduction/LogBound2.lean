module

public import P.ResidueBoxFamilies.OrderReduction.AddIdentity

@[expose] public section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory

theorem logBound_445 {k : ℕ} (hk : 1 ≤ k) {c setoidSmul : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (htsImpl : t = s ^ 2)
    (hs1 : 1 ≤ s) (mulIdentity_8 : (k : ℝ) ≤ s) (hLe_50 : 100 ≤ Θ) (hM1 : 1 ≤ M) (hCLeSetoidSmul : C ≤ Θ ^ setoidSmul)
    (setoidSmul_2 : 10 ^ 8 * Θ ^ (setoidSmul + 3) ≤ Θ ^ c) (setoidSmul_3 : 10 ^ 8 * Θ ^ (setoidSmul + 5) ≤ Θ ^ c) (hkT : (k : ℝ) ≤ T)
    (hLogBound_37 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (ha1Impl : 1 ≤ a)
    (ha2Impl : a ≤ 2) (expInProof_149 : 1 ≤ H) (logDiscr_22 : Real.log (2 * H) ≤ 2 * Θ)
    (sqrtInProof_22 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hM0Impl : (0 : ℝ) ≤ M := by linarith
  have hSqrtEqSqrtNonneg_2 := Real.sqrt_nonneg M
  have hMulEqOne_2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0Impl
  have hSqrtIdentity_10 : Real.sqrt M ≤ M := sqrtLeX hM1
  have hSetoidSmulEqPowNonneg : 0 ≤ Θ ^ setoidSmul := pow_nonneg hFrameIdentity_4.le _
  have hPowIdentity_416 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have kInProof : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have eRImpl : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have hLamLeOne_2 : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) hkT
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hLamLeOne_2
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have i1Impl : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have i2Impl := mul_le_mul i1Impl hlk hLamLeOne_2 (sq_nonneg _)
      have i3Impl := mul_le_mul_of_nonneg_left i2Impl (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul hCLeSetoidSmul hy hy0 hSetoidSmulEqPowNonneg
    have mvPolynomialInProof_12 : Θ ^ setoidSmul * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (setoidSmul + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ setoidSmul * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [hMulEqOne_2, ← pow_add]
    have hBernoulliEqBernoulli'EqZeroOfOdd := mul_le_mul_of_nonneg_right setoidSmul_3 hPowIdentity_416
    have hPowEqLeTrans_12 := mul_nonneg (pow_nonneg hFrameIdentity_4.le (setoidSmul + 5)) hPowIdentity_416
    have eCImpl : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [eCImpl, eRImpl]
    linarith only [hC, mvPolynomialInProof_12, hBernoulliEqBernoulli'EqZeroOfOdd, hPowEqLeTrans_12]
  · have hMulIdentity_96 : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have hEquivPermEqPow_3 : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have differentiableOnEqExp : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hl1Impl : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have hValueEqZero_15 : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have i1Impl : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have i3Impl := mul_le_mul_of_nonneg_right sqrtInProof_22 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) hValueEqZero_15
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [htsImpl, ← pow_mul, Real.log_pow]
        norm_num
      have e3Impl : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg hMulIdentity_96
      have := Real.log_nonneg hEquivPermEqPow_3
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [differentiableOnEqExp]
      exact mul_nonneg (by positivity) hAlgebraMapNeZero
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [differentiableOnEqExp]
      have i1Impl : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have i2Impl := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) i1Impl hAlgebraMapNeZero hc1
      linarith
    have hC := mul_le_mul hCLeSetoidSmul hy hy0 hSetoidSmulEqPowNonneg
    have i3Impl : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have i4Impl := mul_le_mul mulIdentity_8 hSqrtIdentity_10 hSqrtEqSqrtNonneg_2 (by linarith)
    have c1 : 0 ≤ Θ ^ setoidSmul * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg hSetoidSmulEqPowNonneg hc1
    have j1Impl := mul_le_mul_of_nonneg_left i3Impl c1
    have e1 : Θ ^ setoidSmul * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (setoidSmul + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (setoidSmul + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg hFrameIdentity_4.le (setoidSmul + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have j2Impl := mul_le_mul_of_nonneg_left i4Impl c2
    have e2 : 2898 * Θ ^ (setoidSmul + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (setoidSmul + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← htsImpl]; ring]
      ring
    have coeffInProof_53 := mul_le_mul_of_nonneg_right setoidSmul_2 hPowIdentity_416
    have hn3 := mul_nonneg (pow_nonneg hFrameIdentity_4.le (setoidSmul + 3)) hPowIdentity_416
    have eCImpl : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have mulBoundInProof_3 : Θ ^ setoidSmul * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ setoidSmul * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [eCImpl, eRImpl]
    linarith only [hC, mulBoundInProof_3, j1Impl, e1, j2Impl, e2, coeffInProof_53, hn3]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory
