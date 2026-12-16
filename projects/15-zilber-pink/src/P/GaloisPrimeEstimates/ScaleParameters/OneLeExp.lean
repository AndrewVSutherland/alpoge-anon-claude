module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry


theorem powLeMin {T β B τ evalTaylor_3 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (hAddBound_15 : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (hSqrtBound_2 : 1 ≤ evalTaylor_3) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (hExpLeMul_4 : evalTaylor_3 * B ^ E ≤ X) :
    evalTaylor_3 * (β * T ^ 3) ^ cS ≤ X ∧ evalTaylor_3 * B ^ ch ≤ X ∧
      4 * evalTaylor_3 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hValueNonneg_58 : (0:ℝ) < evalTaylor_3 := by linarith
  have hTB : T ≤ B := hB ▸ le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have expInProof_153 : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) coefficientNormInProof
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hPowEqPowLePowRight_83 : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have hPowEqPowLePowLeft_21 : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ hT0Impl.le hTB a
  have hm : ∀ a : ℕ, a ≤ E → evalTaylor_3 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (hPowEqPowLePowRight_83 a E ha) hValueNonneg_58.le) hExpLeMul_4
  have hClosedBallMembership : 0 ≤ X := le_trans (by positivity) hExpLeMul_4
  refine ⟨?_, hm ch (by omega), ?_, ?_⟩
  · have h3 : β * T ^ 3 ≤ B ^ 3 := by
      rw [hB, mul_pow]
      have : β ≤ β ^ 3 := by
        calc β = β * 1 * 1 := by ring
          _ ≤ β * β * β := by gcongr
          _ = β ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (β * T ^ 3) ^ cS ≤ B ^ (3 * cS) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 cS
    exact le_trans (mul_le_mul_of_nonneg_left h4 hValueNonneg_58.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (hPowEqPowLePowLeft_21 _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * evalTaylor_3 * T ^ (4 * (3 * cS + 30) + 4) = evalTaylor_3 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ evalTaylor_3 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 hValueNonneg_58.le
      _ ≤ X := hm _ (by omega)
  · have hminImpl : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans expInProof_153 (by simpa using hPowEqPowLePowRight_83 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (hPowEqPowLePowLeft_21 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hminImpl hClosedBallMembership)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * evalTaylor_3 * B ^ (12 * cS + 130) = evalTaylor_3 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ evalTaylor_3 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 hValueNonneg_58.le
      _ ≤ X := hm _ (by omega)

theorem powBoundInProof_884 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (hH0 : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (hDb : D * T ^ (12 * cS + 262) ≤ 2 * Q) (hUbImpl : Q ≤ 2 * U * T ^ 40) (hPowLeQ_3 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hpowImpl : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ coefficientNormInProof hab
  have hPowEqInvPow : (0:ℝ) < T ^ 40 := pow_pos hT0Impl _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ hH0 hH 2
  have hkeyImpl : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hPowEqInvPow
  have hU0Impl : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have hAevalAevalIdentity : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ coefficientNormInProof) hU0Impl
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH hH0 hT0Impl.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using hpowImpl 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have expInProof_148 : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using hpowImpl 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left expInProof_148 hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hT0Impl (4 * (3 * cS + 30) + 4)).le
    have hMDivisibility : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using hpowImpl 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hT0Impl (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left hMDivisibility hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ coefficientNormInProof)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, hAevalAevalIdentity⟩

theorem oneLeExp_2 {T β evalTaylor_3 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (hSqrtBound_2 : 1 ≤ evalTaylor_3)
    (hq : evalTaylor_3 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (logInProof_150 : Real.log q ≤ T) (hOneLeP_2 : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (hh1Impl : T ^ 40 ≤ h) (hh2Impl : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ DDImpl realInProof_82 : ℕ, 1 ≤ DDImpl ∧ 1 ≤ realInProof_82 ∧ (realInProof_82 : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * DDImpl * T ^ (12 * cS + 262) ∧
      P * h * DDImpl * T ^ 41 ≤ q ∧
      evalTaylor_3 * (β * T ^ 3) ^ cS ≤ ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧ ((DDImpl * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ realInProof_82 ∧
      4 * P * ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * realInProof_82 ∧
      4 * evalTaylor_3 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧
      evalTaylor_3 * (β * T) ^ ch ≤ (realInProof_82 : ℝ) ∧ (realInProof_82 : ℝ) ≤ Real.exp T ∧
      evalTaylor_3 * (β * T) ^ ch ≤ ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧ ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * realInProof_82 ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((DDImpl * h ^ 2 : ℕ) : ℝ) ∧
      10 * evalTaylor_3 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log realInProof_82 ≤ T ∧ Real.log ((DDImpl * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hValueNonneg_58 : (0:ℝ) < evalTaylor_3 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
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
  have hPowEqInvPow : 0 < T ^ 40 := pow_pos hT0Impl _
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
  set realInProof_82 := ⌊Q / T ^ 40⌋₊ with mvPowerSeriesPderiv_2
  have hPowEqLeDivIff : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ ncardInProof_5]; nlinarith
  have hD1 : Q / T ^ k ≤ DDImpl := Nat.le_ceil _
  have hD2Impl : (DDImpl : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hDa : Q ≤ DDImpl * T ^ k := by rw [div_le_iff₀ ncardInProof_5] at hD1; linarith
  have hDb : (DDImpl : ℝ) * T ^ k ≤ 2 * Q := by
    have : (DDImpl : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (DDImpl : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have hPowEqBy_80 : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowEqBy_102 : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ hPowEqInvPow]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) coefficientNormInProof]
    linarith
  have extInProof : (realInProof_82 : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have hU2Impl : Q / T ^ 40 < realInProof_82 + 1 := Nat.lt_floor_add_one _
  have hPowLeQ_3 : (realInProof_82 : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ hPowEqInvPow] at extInProof; linarith
  have hUbImpl : Q ≤ 2 * realInProof_82 * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * realInProof_82 := by linarith
    rw [div_le_iff₀ hPowEqInvPow] at this; linarith
  have hIdealIdentity_20 : (1 : ℝ) ≤ DDImpl := by linarith
  have hClearValue : (1 : ℝ) ≤ realInProof_82 := by linarith
  have hD0 : (0:ℝ) < DDImpl := by linarith
  have listHeightLog : (0 : ℝ) ≤ h := by positivity
  have hPowEqZpowNonneg : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ coefficientNormInProof
  have hsq1 : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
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
  have hT2Impl : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this hPowEqInvPow.le
    linarith
  have hExpIdentity_12 : evalTaylor_3 * B ^ E ≤ realInProof_82 := by
    have h1 : evalTaylor_3 * B ^ E * (2 * T ^ 40) ≤ evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left hT2Impl hSubmoduleDepMembership
    have h2 : evalTaylor_3 * B ^ E * (2 * T ^ 40) ≤ realInProof_82 * (2 * T ^ 40) := by
      have e : evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) = evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (realInProof_82 : ℝ) * (2 * T ^ 40) = 2 * realInProof_82 * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hCoeffIdentity : evalTaylor_3 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) coefficientNormInProof] : (1:ℝ) ≤ 2 * T ^ 40) hT2Impl
    have := mul_le_mul_of_nonneg_left h1 hSubmoduleDepMembership
    have e : evalTaylor_3 * B ^ E * (T ^ k * T ^ 41) = evalTaylor_3 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((DDImpl * h ^ 2 : ℕ) : ℝ) = DDImpl * (h : ℝ) ^ 2 := by push_cast; ring
  have hEle : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, a4Impl⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle hExpIdentity_12
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle (le_trans hExpIdentity_13 hPowEqBy_8)
  obtain ⟨-, -, -, ofNatCond⟩ := powLeMin hT hAddBound_15 hB hτ hSqrtBound_2 hEle hCoeffIdentity
  rw [hk] at hDb
  obtain ⟨u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := powBoundInProof_884 (H := (h : ℝ)) hT hP hIdealIdentity_20 listHeightLog hh2Impl hDb hUbImpl hPowLeQ_3
  have hExpEqLogLeIffLeExp_2 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp hAevalGtElim).1 logInProof_150
  have hU0Impl : (0 : ℝ) < realInProof_82 := by linarith
  have hClosedBallMembership : (0 : ℝ) < DDImpl * (h : ℝ) ^ 2 := by linarith
  refine ⟨DDImpl, realInProof_82, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast hIdealIdentity_20, by exact_mod_cast hClearValue, hPowLeQ_3, ?_, u1, b1Impl, primrecGtUnpair, wittVector, b3Impl, a2, hNLeT_2.trans hExpEqLogLeIffLeExp_2, b2Impl,
    u4.trans (hNLeT_2.trans hExpEqLogLeIffLeExp_2), a4Impl, b4Impl, ofNatCond, (Real.log_le_log hU0Impl hNLeT_2).trans logInProof_150,
    (Real.log_le_log hClosedBallMembership (u4.trans hNLeT_2)).trans logInProof_150⟩
  have := mul_pos hD0 ncardInProof_5
  linarith


end ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory
