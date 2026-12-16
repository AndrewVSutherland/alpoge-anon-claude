module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InvRpowEqOrLtOfLeTheory
open ZeroFreeHalfPlane

theorem powLeS0 {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    toFunToLex τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hLtOfLtOfLeIdentity : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos hLtOfLtOfLeIdentity 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos hLtOfLtOfLeIdentity 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos hLtOfLtOfLeIdentity 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos hLtOfLtOfLeIdentity 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos hLtOfLtOfLeIdentity 375).le
    positivity
  unfold toFunToLex
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem logBound_31 {realInProof T β P u : ℝ} (hRealBound_5 : 100 ≤ realInProof) (hT : T = realInProof ^ 30) (hβ : 1 ≤ β)
    (hLogBound_52 : Real.log β ≤ T) (hP : 1 ≤ P) (hPdimT : P ≤ realInProof) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith
  have hRealIdentity_8 : 0 < realInProof := by linarith
  have filterInProof_54 : 0 < β := by linarith
  have hLeSelfPowIdentity_4 : realInProof ≤ T := by rw [hT]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hT0Impl : 0 < T := by linarith
  have hT2Impl : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ realInProof * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le coefficientNormInProof hβ) hT2Impl
  have hu' : u ≤ 8 * (realInProof * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * realInProof * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) filterInProof_54.le) (sq_nonneg T)
      _ = 8 * (realInProof * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * realInProof * β * T ^ 2 := by linarith
  have differentiableOnEqExp : Real.log (1 + u) ≤ Real.log (16 * realInProof * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * realInProof * β * T ^ 2) = Real.log (16 * realInProof) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hRealIdentity_8) filterInProof_54).ne' (pow_pos hT0Impl 2).ne',
      Real.log_mul (mul_pos (by norm_num) hRealIdentity_8).ne' filterInProof_54.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * realInProof) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * realInProof by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0Impl
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem logNonneg_29 {realInProof T β : ℝ} (hRealBound_5 : 100 ≤ realInProof) (hT : T = realInProof ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * realInProof ^ 61) := by
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith
  have hT2Impl : T ^ 2 = realInProof ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * realInProof ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ coefficientNormInProof)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [hT2Impl]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ realInProof by linarith) (le_trans zero_le_one hY)
  rw [hT2Impl]
  linarith

theorem cardBound_48 {realInProof T β τ d P u Γ q q' : ℝ} {c : ℕ} (hRealBound_5 : 100 ≤ realInProof) (hT : T = realInProof ^ 30) (hc : 1000 ≤ c)
    (hPowBound_72 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (hd0Impl : 0 ≤ d) (hd : d ≤ realInProof) (hP : 1 ≤ P) (hPdimT : P ≤ realInProof) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * realInProof) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (realInProof ^ 1000)⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith
  have hRealIdentity_8 : 0 < realInProof := by linarith
  have hTT : realInProof ≤ T := by rw [hT]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hMulBound_26 : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hPowEqLeTrans_34 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ hMulBound_26 hc) hPowBound_72
  have hAddBound_15 : 1 ≤ β := le_trans (one_le_pow₀ hMulBound_26) hPowEqLeTrans_34
  have filterInProof_54 : 0 < β := by linarith
  have hValueNonneg_44 : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos filterInProof_54 hRealIdentity_8) 3) hΓ
  have hu' : u ≤ 8 * realInProof * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) filterInProof_54.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ hValueNonneg_44 (pow_pos filterInProof_54 2)]
    calc d * u * β ^ 2 ≤ realInProof * (8 * realInProof * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 hRealIdentity_8.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * realInProof ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * realInProof ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (pow_pos filterInProof_54 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * realInProof) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have hq0Impl : 0 < q' * Γ := mul_pos h hValueNonneg_44
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hd0Impl hu0) hq') hq0Impl hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ hMulBound_26 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := hPowEqLeTrans_34
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos filterInProof_54 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 filterInProof_54.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have h8Impl : 8 * T ^ 2 * realInProof ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = realInProof ^ 1000 * realInProof ^ 20 := by rw [hT]; ring
    have b : 8 ≤ realInProof ^ 20 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ hMulBound_26 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos hRealIdentity_8 1000).le
    have eventuallyMem : 8 * realInProof ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * realInProof ^ 1000 = T ^ 2 * (8 * realInProof ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left eventuallyMem (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (realInProof ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos filterInProof_54 2) (pow_pos hRealIdentity_8 1000)]
    have := le_self_pow₀ hAddBound_15 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InvRpowEqOrLtOfLeTheory
