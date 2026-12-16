module

public import Mathlib

@[expose] public section

noncomputable section
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvEqOneDivInvNonnegTheory

theorem matrixBound_156 {d algebraMapInProof submoduleInProof_30 BbImpl e₁ e G Λ M S₀ matrixInProof_38 S : ℝ} (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hcM : algebraMapInProof ≤ M)
    (hR1 : 1 ≤ submoduleInProof_30) (primeCondition_23 : submoduleInProof_30 ≤ M) (hB0 : 0 ≤ BbImpl) (hMBound_8 : BbImpl ≤ M) (he₁ : 0 < e₁) (hOneBound_63 : e₁ ≤ 1)
    (hOneLePow_2 : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (hOneLeMul_6 : 1 ≤ e * M) (hG0Impl : 0 ≤ G) (hGLeMul : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (hCardIdentity_4 : S₀ = d * (submoduleInProof_30 + 2))
    (hHt : matrixInProof_38 = d * BbImpl + algebraMapInProof * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * matrixInProof_38) / e ^ 3 ≤ Λ ∧
      d * (matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have hM0Impl : 0 < M := by linarith
  have hd0Impl : 0 ≤ d := by linarith
  have hMulBound_28 : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ algebraMapInProof := by linarith
  have hByIdentity_35 : 0 < S₀ := by rw [hCardIdentity_4]; positivity
  have hPowIdentity_449 : S₀ ≤ 3 * M ^ 2 := by rw [hCardIdentity_4]; nlinarith
  have hPowEqBy_552 : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have hie : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have hInvNonnegIdentity_7 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have hq0Impl : 0 < 2 * S₀ / e₁ := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) hPowEqBy_552 (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have differentiableOnEqExp : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos hq0Impl; linarith
  have hMatrixIdentity_11 : 0 ≤ matrixInProof_38 := by rw [hHt]; positivity
  have hMatrixEqBy_31 : matrixInProof_38 ≤ 19 * M ^ 9 := by
    rw [hHt]
    have h1 : d * BbImpl ≤ M * M := mul_le_mul hMulBound_28 hMBound_8 hB0 hM0Impl.le
    have h2 : algebraMapInProof * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM hMulBound_28 hd0Impl hM0Impl.le) hPowIdentity_449 hByIdentity_35.le (by positivity)) differentiableOnEqExp hLogNonneg
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * matrixInProof_38) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul hMulBound_28 (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ hd0Impl hMulBound_28 3) (by positivity)
        (by positivity)) hMatrixEqBy_31 hMatrixIdentity_11 (by positivity)) (by positivity) hM0Impl.le
    have hPowIdentity_476 : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * matrixInProof_38) / e ^ 3 = d * (8 * S₀ * d ^ 3 * matrixInProof_38) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ hInvNonnegIdentity_7 hie 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right hPowIdentity_476 (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have hMulEqOne_2 : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have hPowEqLeRfl : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) hie hInvNonnegIdentity_7 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have hMulIdentity_399 : 0 ≤ 2 * S / e := by positivity
    have hcSImpl : algebraMapInProof * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le hM0Impl.le) hPowEqLeRfl hMulIdentity_399 (by positivity)
    have frameInProof_17 : G ≤ M ^ 9 := hGLeMul.trans (le_self_pow₀ hM1 (by norm_num))
    have hLogEqMulLeMulOfNonnegLeft_3 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have hinImpl : matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have hLogEqAddNonneg : 0 ≤ matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e) := by positivity
    have hA : d * (matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul hMulBound_28 hinImpl hLogEqAddNonneg hM0Impl.le
    have hCardIdentity_13 : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     hInvNonnegIdentity_7 hie 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right hCardIdentity_13 (pow_pos hM0Impl 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have hAlgebraMapDistinct_9 : e ≠ 0 := he.ne'
    have hSneImpl : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (matrixInProof_38 + G + algebraMapInProof * S * (2 * S / e)) = A at key ⊢
    have hidImpl : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := hidImpl
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvEqOneDivInvNonnegTheory
