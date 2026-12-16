module

public import P.WittLinearExtension.ModuleRealization.SumBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

theorem logLeMul_2 {C : ℝ} (hC : 920 ≤ C) (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ logInProof_7 C k R H := by
  unfold logInProof_7
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := logNonneg_18 H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · have h0Impl : (k : ℝ) * R = 0 := by exact_mod_cast h0
    have h3 : (k : ℝ) ^ 3 * R ^ 2 = k     * ((k : ℝ) * R) ^ 2 := by ring
    have hz : (k : ℝ) ^ 3 * R ^ 2 = 0     := by rw [h3, h0Impl]; ring
    have e : C * (k : ℝ) ^ 3 * R ^ 2 *    Real.log (2 * H) = C * ((k : ℝ) ^ 3 * R ^ 2) * Real.log (2 * H) := by ring
    rw [e, hz, h0Impl]
    simp
  · have hValueEqZero_15 : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero fun    h => by simp [h] at hpos
      exact_mod_cast this
    have coefficientNormInProof : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hsplit : Real.log (2 * H * ((k : ℝ)    * R)) = Real.log (2 * H) + Real.log ((k : ℝ) * R) :=
      Real.log_mul (by positivity) (by positivity)
    have hle : Real.log ((k : ℝ) * R) ≤ Real.log (2 * ((k : ℝ) * R)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hk2Impl : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
      have : ((k : ℝ) * R) ^ 2 = k ^ 2 * R ^    2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hL
      have : (0 : ℝ) ≤ k ^ 2 * R ^ 2 := by positivity
      nlinarith
    have coefficientNormMvPolynomial : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by positivity
    have hT2Impl : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R)) ≤
        ((k : ℝ) * R) ^ 2 * Real.log (2 * H)    + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left hle     (by positivity : (0 : ℝ) ≤ ((k : ℝ) * R) ^ 2)
      linarith
    have e1 : 920 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ C * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) :=
      mul_le_mul_of_nonneg_right hC coefficientNormMvPolynomial
    have e2 : 920 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) ≤
        C * (((k : ℝ) * R) ^ 2 * Real.log (2    * ((k : ℝ) * R))) := mul_le_mul_of_nonneg_right hC coefficientNormInProof
    have e3Impl : (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) := by ring
    rw [e3Impl]
    nlinarith

end ZeroFreeHalfPlane.ModelCondition
