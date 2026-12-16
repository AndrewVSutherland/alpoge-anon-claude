module
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound
public import P.GaloisPrimeEstimates.ScaleParameters.OneLeExp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LeMulOfOneLeLeftMinTheory
open ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory

theorem powBoundInProof_534 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (hH0 : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (hDb : D * T ^ (12 * cS + 265) ≤ 2 * Q) (hUbImpl : Q ≤ 2 * U * T ^ 41) (hPowLeQ_3 : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hpowImpl : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ coefficientNormInProof hab
  have hPowEqLeTrans_15 : (0:ℝ) < T ^ 41 := pow_pos hT0Impl _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    have e : 4 * T ^ 82 = (2 * T ^ 41) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ hH0 hH 2
  have hkeyImpl : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hPowEqLeTrans_15
  have hU0Impl : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 224) := by positivity
    linarith
  have hAevalAevalIdentity : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ coefficientNormInProof) hU0Impl
    linarith
  have hAevalIdentity_15 : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T ^ 3 * (2 * T ^ 41) := by
      rcases le_total 0 P with hP0 | hP0
      · exact mul_le_mul hP hH hH0 hAevalIdentity_15
      · have : P * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP0 hH0
        have : 0 ≤ T ^ 3 * (2 * T ^ 41) := by positivity
        linarith
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using hpowImpl 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl 85).le
      linarith
    have h4 : D * (4 * T ^ 85) ≤ D * T ^ (12 * cS + 265) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T ^ 3 * (2 * T ^ 41) * D * T ^ 41 = 2 * (D * T ^ 85) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have expInProof_148 : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using hpowImpl 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl (82 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (82 + 3 * cS)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left expInProof_148 hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (82 + 3 * cS)) = 16 * (D * T ^ (82 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have realInProof_52 : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) realInProof_52 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hT0Impl (4 * (3 * cS + 30) + 4)).le
    have hMDivisibility : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 15 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using hpowImpl 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl (12 * cS + 209)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 209)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left hMDivisibility hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 209 = 12 * cS + 124 + 85 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 209)) = 64 * (D * T ^ (12 * cS + 209)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ coefficientNormInProof)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, hAevalAevalIdentity⟩

theorem oneLeExp_3 {T β evalTaylor_3 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (hSqrtBound_2 : 1 ≤ evalTaylor_3)
    (hq : evalTaylor_3 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (logInProof_150 : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (hh1Impl : T ^ 41 ≤ h) (hh2Impl : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ DDImpl realInProof_82 : ℕ, 1 ≤ DDImpl ∧ 1 ≤ realInProof_82 ∧ (realInProof_82 : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * DDImpl * T ^ (12 * cS + 265) ∧
      P * h * DDImpl * T ^ 41 ≤ q ∧
      evalTaylor_3 * (β * T ^ 3) ^ cS ≤ ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧ ((DDImpl * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ realInProof_82 ∧
      4 * P * ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * realInProof_82 ∧
      4 * evalTaylor_3 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧
      evalTaylor_3 * (β * T) ^ ch ≤ (realInProof_82 : ℝ) ∧ (realInProof_82 : ℝ) ≤ Real.exp T ∧
      evalTaylor_3 * (β * T) ^ ch ≤ ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧ ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * realInProof_82 ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (realInProof_82 : ℝ) ≤ q ∧ ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hValueNonneg_58 : (0:ℝ) < evalTaylor_3 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have hAddBound_15 : 1 ≤ β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  clear hβ
  have hTB : T ≤ β * T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have expInProof_153 : β ≤ β * T := le_mul_of_one_le_right (by linarith) coefficientNormInProof
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hLeTransIdentity_49 : 100 ≤ B := by linarith
  have hBEImpl : 1 ≤ B ^ E := one_le_pow₀ hB1
  have ncardInProof_5 : 0 < T ^ k := pow_pos hT0Impl _
  have hPowEqInvPow : 0 < T ^ 41 := pow_pos hT0Impl _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have hCardIdentity_19 : evalTaylor_3 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc evalTaylor_3 * T ^ k * T ^ 41 * B ^ E ≤ evalTaylor_3 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = evalTaylor_3 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have realInProof_53 : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ evalTaylor_3 * B ^ E := by nlinarith
      nlinarith [mul_pos ncardInProof_5 (pow_pos hT0Impl 41)]
    linarith
  have hPowEqLeTrans_15 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ coefficientNormInProof
  have hAevalGtElim : 0 < Q := by nlinarith [mul_pos ncardInProof_5 (pow_pos hT0Impl 41)]
  set DDImpl := ⌈Q / T ^ k⌉₊ with hDD
  set realInProof_82 := ⌊Q / T ^ 41⌋₊ with mvPowerSeriesPderiv_2
  have hPowEqLeDivIff : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ ncardInProof_5]; nlinarith
  have hD1 : Q / T ^ k ≤ DDImpl := Nat.le_ceil _
  have hD2Impl : (DDImpl : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hDa : Q ≤ DDImpl * T ^ k := by rw [div_le_iff₀ ncardInProof_5] at hD1; linarith
  have hDb : (DDImpl : ℝ) * T ^ k ≤ 2 * Q := by
    have : (DDImpl : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (DDImpl : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have hPowEqBy_80 : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowEqBy_102 : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ hPowEqInvPow]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have : T ^ 41 * 2 ≤ T ^ 41 * T ^ 2 := mul_le_mul_of_nonneg_left h2 hPowEqInvPow.le
    linarith
  have extInProof : (realInProof_82 : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have hU2Impl : Q / T ^ 41 < realInProof_82 + 1 := Nat.lt_floor_add_one _
  have hPowLeQ_3 : (realInProof_82 : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ hPowEqInvPow] at extInProof; linarith
  have hUbImpl : Q ≤ 2 * realInProof_82 * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * realInProof_82 := by linarith
    rw [div_le_iff₀ hPowEqInvPow] at this; linarith
  have hIdealIdentity_20 : (1 : ℝ) ≤ DDImpl := by linarith
  have hClearValue : (1 : ℝ) ≤ realInProof_82 := by linarith
  have hD0 : (0:ℝ) < DDImpl := by linarith
  have listHeightLog : (0 : ℝ) ≤ h := by positivity
  have hPowEqZpowNonneg : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ coefficientNormInProof
  have hsq1 : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ hPowEqInvPow.le hh1Impl 2
  have hPowEqBy_8 : (DDImpl : ℝ) ≤ DDImpl * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans hPowEqZpowNonneg hsq1) hD0.le; linarith
  have hSubmoduleDepMembership : 0 ≤ evalTaylor_3 * B ^ E := by positivity
  have hExpIdentity_13 : evalTaylor_3 * B ^ E ≤ DDImpl := by
    have h0 : evalTaylor_3 * B ^ E ≤ evalTaylor_3 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left hPowEqLeTrans_15 hSubmoduleDepMembership; linarith
    have h1 : evalTaylor_3 * B ^ E * T ^ 41 * T ^ k ≤ DDImpl * T ^ k := by
      have e : evalTaylor_3 * B ^ E * T ^ 41 * T ^ k = evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 ncardInProof_5
    linarith
  have hT2Impl : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this hPowEqInvPow.le
    linarith
  have hExpIdentity_12 : evalTaylor_3 * B ^ E ≤ realInProof_82 := by
    have h1 : evalTaylor_3 * B ^ E * (2 * T ^ 41) ≤ evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left hT2Impl hSubmoduleDepMembership
    have h2 : evalTaylor_3 * B ^ E * (2 * T ^ 41) ≤ realInProof_82 * (2 * T ^ 41) := by
      have e : evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) = evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (realInProof_82 : ℝ) * (2 * T ^ 41) = 2 * realInProof_82 * T ^ 41 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hCoeffIdentity : evalTaylor_3 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 41) coefficientNormInProof] : (1:ℝ) ≤ 2 * T ^ 41) hT2Impl
    have := mul_le_mul_of_nonneg_left h1 hSubmoduleDepMembership
    have e : evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) = evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((DDImpl * h ^ 2 : ℕ) : ℝ) = DDImpl * (h : ℝ) ^ 2 := by push_cast; ring
  have hEle : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, a4Impl⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle hExpIdentity_12
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle (le_trans hExpIdentity_13 hPowEqBy_8)
  obtain ⟨-, -, -, ofNatCond⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle hCoeffIdentity
  rw [hk] at hDb
  obtain ⟨u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := powBoundInProof_534 (H := (h : ℝ)) hT hP hIdealIdentity_20 listHeightLog hh2Impl hDb hUbImpl hPowLeQ_3
  have hExpEqLogLeIffLeExp_2 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp hAevalGtElim).1 logInProof_150
  refine ⟨DDImpl, realInProof_82, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast hIdealIdentity_20, by exact_mod_cast hClearValue, hPowLeQ_3, ?_, u1, b1Impl, primrecGtUnpair, wittVector, b3Impl, a2, hNLeT_2.trans hExpEqLogLeIffLeExp_2, b2Impl,
    u4.trans (hNLeT_2.trans hExpEqLogLeIffLeExp_2), a4Impl, b4Impl, ofNatCond, hNLeT_2, u4.trans hNLeT_2⟩
  have := mul_pos hD0 ncardInProof_5
  linarith


theorem algebraMapBound_5 {T β Λ d algebraMapInProof : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (hd0Impl : 0 ≤ d) (hd : d ≤ T) (hAlgebraMapNonneg : 0 ≤ algebraMapInProof) (hAlgebraMapLeT : algebraMapInProof ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := logBound_101 (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ coefficientNormInProof
  have hCardLeR : T ^ ch ≤ T ^ (ch + 2) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by rw [pow_add]; ring
    have h2 : (2:ℝ) ≤ T * T ^ ch := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ T - 1) (by linarith : (0:ℝ) ≤ T * T ^ ch - 2)]
  have hdR : d * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : algebraMapInProof * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    (mul_le_mul_of_nonneg_right hAlgebraMapLeT (by linarith)).trans (hTR.trans (by linarith))
  have inlInr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right (by nlinarith) he0.le)
  have hL0Impl : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ coefficientNormInProof)
  have hX : N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      have hNN : (0:ℝ) ≤ N * N := by positivity
      calc algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (algebraMapInProof * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_right hcR (mul_nonneg hNN hL0Impl)
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hNN) (by positivity)
        _ = _ := by ring
    linarith
  have hClosedBallMembership : 0 ≤ N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) hL0Impl)
  have hDLeN : d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) ≤
      8 * (N * (T ^ (ch + 2) + 2)) * N ^ 3 * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ ch) + algebraMapInProof * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) hClosedBallMembership
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  refine ⟨(div_le_div_of_nonneg_right hDLeN (by positivity)).trans t1, t2, t3Impl, ?_, hX.trans ltOfLeOfNeSubAddCancel⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  exact this.trans univPiFinset

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LeMulOfOneLeLeftMinTheory
