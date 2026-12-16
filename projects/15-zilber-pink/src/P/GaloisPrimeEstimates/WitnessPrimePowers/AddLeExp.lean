module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.OneDivLeOneDivOfLeInvAntiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addLeExp {T T₂ e₁ e₂ G₁ G₂ algebraMapInProof : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (hLe_134 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (hAlgebraMapLeT : algebraMapInProof ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * algebraMapInProof * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ algebraMapInProof ≤ T₂ := by
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hOneLePowIdentity_6 : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ coefficientNormInProof
  have hDistIdentity_10 : (0:ℝ) < T₂ := by linarith
  have hPowEqPowLePowRight_45 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have coefficientNormInProof_3 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hT2Impl : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hcoordEach_2 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hPowEqLeSelfPow_7 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have hLeTotal : (10000:ℝ) ≤ T₂ := by linarith
  have inlInr : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hd0Impl : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have cardInProof_125 : (N:ℝ) ≤ T₂ := hN.trans (coefficientNormInProof_3.trans hPowEqPowLePowRight_45)
  have hMulPosIdentity : 0 ≤ e₂ := by rw [he₂]; positivity
  have hLeTransIdentity_2 : 0 ≤ e₁ := by rw [he₁]; positivity
  have hPowEqOneLePow_13 : (0:ℝ) < T₂ ^ 10 := by positivity
  have hTMemRange_2 : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have hPowEqPowLePowRight_112 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ hOneLePowIdentity_6 (by norm_num)
  have key1Impl : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) cardInProof_125 inlInr hDistIdentity_10.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one hPowEqOneLePow_13).2 key1Impl
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [hTMemRange_2]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h hMulPosIdentity
      _ = e₂ := one_mul _
  have hOneDivLeOneDivOfLeIdentity : e₂ ≤ 1 / 100 := hLe_134.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg inlInr hLeTransIdentity_2
  have hMulLeMulOfNonnegRightIdentity_2 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have hRestrictNormalEqPowOrderOfEqOne : algebraMapInProof ^ 2 ≤ T := by
    rcases le_total (algebraMapInProof ^ 2) 1 with h | h
    · linarith
    · calc algebraMapInProof ^ 2 ≤ (algebraMapInProof ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = algebraMapInProof ^ 10 := by ring
        _ ≤ T := hAlgebraMapLeT
  have extInProof_11 : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ inlInr hN 4
  have hbig : 2500 * algebraMapInProof ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * algebraMapInProof ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) hRestrictNormalEqPowOrderOfEqOne (sq_nonneg _) (by positivity)
    have h2 : 2500 * algebraMapInProof ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 extInProof_11 (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have hd2Impl : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
  have hPowEqLeTrans_2 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) hd2Impl (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ hOneLePowIdentity_6 (by norm_num)
    linarith
  have hPowEqBy_241 : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ hPowEqOneLePow_13 (pow_le_pow_right₀ hOneLePowIdentity_6 (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * algebraMapInProof * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * algebraMapInProof ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLePowIdentity_6)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul hPowEqLeTrans_2 hPowEqBy_241 hLeTransIdentity_2 (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total algebraMapInProof 1 with h | h
    · linarith
    · nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.OneDivLeOneDivOfLeInvAntiTheory
