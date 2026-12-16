module

public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem matrixBound_103 {β T matrixInProof_19 matrixInProof_20 e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hMatrixBound_2 : matrixInProof_20 ≤ β * T ^ 2)
    (hMatrixNonneg_2 : 0 ≤ matrixInProof_20) (hMatrixNonneg : 0 ≤ matrixInProof_19 * e) (hMatrixLePow_4 : matrixInProof_19 * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (hTMemRange_2 : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (hPowBound_89 : R₀ ≤ 3 * β * T ^ 6) (hOrdNonneg : 0 ≤ Ord) (hOrdLePow : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + matrixInProof_19 * e) + 2 * matrixInProof_20 * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← hBdefImpl] at hMatrixLePow_4 hTMemRange_2 hq hq'
  have hDerivativeIdentity_6 : β = B * T ^ 10 := by rw [hBdefImpl, div_mul_cancel₀ _ hP.ne']
  clear hBdefImpl
  subst hDerivativeIdentity_6
  have hPowEqBy_174 : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hPowEqBy_174)
  have hB0 : 0 < B := by linarith
  have hk0Impl : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq0Impl : (0 : ℝ) < q := by linarith
  have hEquivIdentity_2 : (0 : ℝ) < q * k := mul_pos hq0Impl hk0Impl
  have hE : e₁ + matrixInProof_19 * e ≤ 2 * B := by linarith
  have hMatrixEqBy_48 : matrixInProof_20 * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ hk0Impl]
    calc matrixInProof_20 * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right hMatrixBound_2 (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have setInProof_6 : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ hEquivIdentity_2]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := hOrdLePow
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) hq0Impl.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := hPowBound_89
      _ = 3 * (B * T ^ 16) := by ring
  have hcomapImpl : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ coefficientNormInProof)
  have hq2Impl : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul hq2Impl hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) setInProof_6 (div_nonneg hOrdNonneg hEquivIdentity_2.le) (by linarith)
  have t3Impl : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have htargetInProof : 0 ≤ B * (B * T ^ 16) := by positivity
  have hinImpl : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have e3Impl : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have e4 : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr hinImpl
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff hT0Impl.ne']
    ring
  have h8Impl : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ coefficientNormInProof)
  have h9Impl : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have e5 : 2 * matrixInProof_20 * T ^ 2 / k = 2 * (matrixInProof_20 * T ^ 2 / k) := by ring
  rw [hr, e5]
  linarith

theorem errLePow {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (hLamBound_4 : ρ ≤ T) (hErrBound : 0 ≤ err)
    (hErrLePow : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) hErrLePow hErrBound (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hderivPowAt : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have hmarkedImpl : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left hderivPowAt (by positivity)
    have h10Impl : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [h10Impl]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end ZeroFreeHalfPlane
