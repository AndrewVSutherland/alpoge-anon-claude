module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.DepthProfiles.AddLeMul
public import P.GaloisPrimeEstimates.DepthProfiles.ExpPos
public import P.GaloisPrimeEstimates.DepthProfiles.LogLeM
public import P.GaloisPrimeEstimates.DepthProfiles.ExistsPowNonneg
public import P.GaloisPrimeEstimates.DepthProfiles.PrimesNEqDepthLeData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

set_option maxHeartbeats 800000 in
theorem logBound_174 (c c' subalgebraMatrixOfReal cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : PrimesNEqDepthLeData c c' subalgebraMatrixOfReal cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨traceEnd, hbT⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + subalgebraMatrixOfReal + 1 := ⟨_, rfl⟩
  obtain ⟨hPowEqBy_3, indepInProof_46⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * subalgebraMatrixOfReal + c' + subalgebraMatrixOfReal := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (hPowEqBy_3 + A) * (c' + subalgebraMatrixOfReal + cH) := ⟨_, rfl⟩
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ : ∃ n : ℕ, n = W + hPowEqBy_3 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨submoduleInProof_39, hordle⟩ : ∃ n : ℕ, n = (KerIsOfFinAddOrderRangeKerData + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨IsLeastCondition, hLogLePow_14⟩ : ∃ n : ℕ, n = submoduleInProof_39 + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = traceEnd * IsLeastCondition := ⟨_, rfl⟩
  obtain ⟨b, hbdImpl⟩ : ∃ n : ℕ, n = traceEnd * W := ⟨_, rfl⟩
  obtain ⟨SubmoduleCardCondition_3, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨MvPolynomialIsHomogeneousCondition_2, hDn⟩ : ∃ n : ℕ, n = traceEnd * (submoduleInProof_39 + 1) + SubmoduleCardCondition_3 * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have hW1Impl : (hPowEqBy_3 + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hW2Impl : (hPowEqBy_3 + 1) * subalgebraMatrixOfReal ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hW3 : (hPowEqBy_3 + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hTraceEndEqLeTrans : traceEnd ≤ MvPolynomialIsHomogeneousCondition_2 := le_trans (Nat.le_mul_of_pos_right traceEnd (by omega : 0 < submoduleInProof_39 + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := addLeMul_9
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((logLeM_2 (MvPolynomialIsHomogeneousCondition_2 : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨MvPolynomialIsHomogeneousCondition_2, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have hPowEqCalc : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have tendstoAtTop_26 : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have hMulIdentity_68 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have hDescFactorial : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have hGenEqBy : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have hValuationEqZeroLtIff_2 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have hule : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ traceEnd := ⟨_, rfl⟩
  have coefficientNormInProof : 1 ≤ T := by rw [hT]; exact hGenEqBy traceEnd
  have hT0Impl : 0 < T := by linarith
  have hTleImpl : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ coefficientNormInProof h
  have hLtOfLtOfLeIdentity : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hT0Impl n
  have hPowEqOneLePow_35 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ coefficientNormInProof
  have logNumberField_3 : ∀ n : ℕ, n ≤ traceEnd → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact hule n traceEnd h
  have hm2Impl : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have hPowOneIdentity : (m : ℝ) ≤ T := by simpa using logNumberField_3 1 (by omega)
  have hPowEqZpowNonneg_2 : 200 ≤ T := by linarith
  have hPowIdentity_306 : (m : ℝ) ^ 2 ≤ T := logNumberField_3 2 (by omega)
  have hPowIdentity_80 : (m : ℝ) ^ 3 ≤ T := logNumberField_3 3 (by omega)
  have hMulEqBy_14 : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have hLogEqLeTrans_5 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using hTleImpl 1 n h
  obtain ⟨q, hqp, hq1Impl, hq2Impl⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have hResDistinct : (m : ℝ) ^ a < q := by exact_mod_cast hq1Impl
  have hExpEqBy_2 : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast hq2Impl
  have hq0Impl : (0 : ℝ) < q := lt_trans (hValuationEqZeroLtIff_2 a) hResDistinct
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using hule 1 a (by omega)
  have hLogBound_46 : (m : ℝ) ≤ q := hua.trans hResDistinct.le
  have hAddIdentity_38 : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (hValuationEqZeroLtIff_2 a).le
    rw [pow_succ]; linarith
  have hLogLePow_13 : (q : ℝ) ≤ T := hAddIdentity_38.trans (logNumberField_3 _ (by omega))
  have hOneLtIdentity_2 : (1 : ℝ) ≤ q := by linarith
  have hqleImpl : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hOneLtIdentity_2 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := Real.log_nonneg hOneLtIdentity_2
  have hLogEqBy_160 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log hq0Impl hAddIdentity_38
    rwa [Real.log_pow] at this
  have logNumberField_4 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, hValueNonneg_21, hLe_62, hPowEqBy_14, hByIdentity_6, hVrEqExp, logInProof_150, hDepthLe_10, hExpIdentity_10, hKL, htop, hExpEqBy_8, hOneLeMul_2⟩ :=
    expPos_9 c c' a (by omega) (by omega) hPowEqCalc hMulEqBy_14 hResDistinct hExpEqBy_2
  have hE0 : 0 < Real.exp (L * η) := Real.exp_pos _
  have hEqImpl : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 hT0Impl; linarith
    have := mul_le_mul_of_nonneg_left h1 hq0Impl.le
    linarith
  have hIndepGt_2 : Real.exp (L * η) ≤ T := hEqImpl.trans hLogLePow_13
  have hENNRealEqBy_3 : (K : ℝ) ≤ T := hOneLeMul_2.trans (logNumberField_3 _ (by omega))
  have expInProof_157 : Real.exp (K * η) ≤ T := hExpEqBy_8.trans (logNumberField_3 _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (MvPolynomialIsHomogeneousCondition_2 : ℝ) * Real.log m := ⟨_, rfl⟩
  have hLogIdentity_75 : ∀ N : ℕ, N ≤ MvPolynomialIsHomogeneousCondition_2 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have hDepthLe : ∀ N : ℕ, N ≤ MvPolynomialIsHomogeneousCondition_2 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) logNumberField_4).trans (hLogIdentity_75 N h)
  have hLe_53 : 2 ≤ ℓ := by have := hDepthLe 2 (by omega); push_cast at this; linarith
  have hLogEqLeTrans : 1 ≤ ℓ := by linarith
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hAddIdentity_173 : (M : ℝ) + b + 1 ≤ ℓ := by have := hDepthLe (M + b + 1) (by omega); push_cast at this; linarith
  have hContinuousEqContinuousConst : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have hPowEqLeSelfPow_21 : ℓ ≤ ℓ ^ c := le_self_pow₀ hLogEqLeTrans (by omega)
  have hLogEqLogLeSubOneOfPos_3 : ℓ ≤ m := hPowEqLeSelfPow_21.trans hContinuousEqContinuousConst
  have hPowEqPowNonneg : 0 ≤ ℓ ^ c := pow_nonneg hValueNonneg_25 c
  have hLogIdentity_64 : Real.log q ≤ ℓ := hLogEqBy_160.trans (hLogIdentity_75 _ (by omega))
  have hLogBound_37 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact hLogIdentity_75 traceEnd hTraceEndEqLeTrans
  have hSubmoduleEqHordle : T ^ submoduleInProof_39 = T ^ ((KerIsOfFinAddOrderRangeKerData + A) * 20) * T ^ Z * T := by rw [hordle, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ submoduleInProof_39 := by
    rw [div_inv_eq_mul, hSubmoduleEqHordle]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left hPowEqZpowNonneg_2 (hLtOfLtOfLeIdentity Z).le
    have h4 := mul_le_mul_of_nonneg_right (hPowEqOneLePow_35 ((KerIsOfFinAddOrderRangeKerData + A) * 20)) (mul_pos (hLtOfLtOfLeIdentity Z) hT0Impl).le
    have h5 := hPowEqOneLePow_35 Z
    linarith
  obtain ⟨ω, lo, hOneLeLo, hLogEqBy_2, consValFinOne, floorNatCast, hΛ⟩ :=
    hx₀ (T ^ submoduleInProof_39) (tendstoAtTop_26.trans (hPowOneIdentity.trans (hLogEqLeTrans_5 submoduleInProof_39 (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (hLtOfLtOfLeIdentity Z)) (inv_le_one_of_one_le₀ (hPowEqOneLePow_35 Z)) hxx
  have hPowEqBy_202 : T ^ KerIsOfFinAddOrderRangeKerData ≤ (lo : ℝ) := by
    have h1 := hTleImpl (KerIsOfFinAddOrderRangeKerData + 1) submoduleInProof_39 (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (hLtOfLtOfLeIdentity KerIsOfFinAddOrderRangeKerData).le
    have h3 := hPowEqOneLePow_35 KerIsOfFinAddOrderRangeKerData
    linarith
  have hInvAnti_3 : (1 : ℝ) ≤ lo := (hPowEqOneLePow_35 KerIsOfFinAddOrderRangeKerData).trans hPowEqBy_202
  have logInProof_158 : 2 * (lo : ℝ) ≤ T ^ (submoduleInProof_39 + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (hLtOfLtOfLeIdentity submoduleInProof_39).le
    linarith
  have hLogBound_41 : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (submoduleInProof_39 + 1)) := Real.log_le_log (by linarith) logInProof_158
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (hLogIdentity_75 _ (by omega))
  have hPowEqPowLePowRight_15 : T ^ ((KerIsOfFinAddOrderRangeKerData + A) * 20) ≤ ω.Λ := by
    have hz := (hLtOfLtOfLeIdentity Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ submoduleInProof_39 / 40 = T ^ ((KerIsOfFinAddOrderRangeKerData + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [hSubmoduleEqHordle]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (hLtOfLtOfLeIdentity ((KerIsOfFinAddOrderRangeKerData + A) * 20)).le
    linarith
  have hP1 : (T ^ hPowEqBy_3 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTleImpl _ _ hW1Impl
  have hP2 : (T ^ hPowEqBy_3 * T) ^ subalgebraMatrixOfReal ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTleImpl _ _ hW2Impl
  have hdimLe : (T ^ hPowEqBy_3 * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact hTleImpl _ _ hW3
  have hPowIdentity_111 : T ^ W ≤ T ^ KerIsOfFinAddOrderRangeKerData := hTleImpl _ _ (by omega)
  have hToRealEqBy : T ^ W ≤ (lo : ℝ) := hPowIdentity_111.trans hPowEqBy_202
  have hPowBound_107 : T ^ W ≤ ω.Λ := hPowIdentity_111.trans ((hTleImpl _ _ (by omega)).trans hPowEqPowLePowRight_15)
  have hPowEqOneLePow_19 : 1 ≤ T ^ W := hPowEqOneLePow_35 W
  have hPowEqPowMul_15 : T ^ IsLeastCondition = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have hMatrixBoundIdentity : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X hClosedBallMembership hX =>
    mulLePow_33 coefficientNormInProof hu0.le hLogBound_46 logInProof_158 (by rw [← hLogLePow_14, hPowEqPowMul_15]) hClosedBallMembership hX
  obtain ⟨naturalInProof_16, hNatural_4⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + naturalInProof_16 + b := ⟨_, rfl⟩
  have hXLePow_3 : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X hClosedBallMembership hX =>
    powBoundInProof_251 coefficientNormInProof hu0.le hLogBound_46 hOneLtIdentity_2 (by linarith) logInProof_158 (by rw [← hLogLePow_14, hPowEqPowMul_15]) hClosedBallMembership hX (by omega)
  have hTaylorOne : (T ^ hPowEqBy_3 * T) ^ subalgebraMatrixOfReal ≤ (q : ℝ) ^ b := by
    calc (T ^ hPowEqBy_3 * T) ^ subalgebraMatrixOfReal ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, hbdImpl]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le hLogBound_46 b
  have hExpEqExpLog_3 : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one hPowEqPowNonneg
  have hValueEqZero_15 : (k : ℝ) ≤ (SubmoduleCardCondition_3 : ℝ) * m := by
    rw [hk, hNatural_4, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have hLogEqBy_67 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((SubmoduleCardCondition_3 : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul hValueEqZero_15 hLogEqBy_160 hLogEqLogNonneg_4 (by positivity)
      _ = (m : ℝ) * (((SubmoduleCardCondition_3 * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (hLogIdentity_75 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hLogEqLeTrans (by norm_num)) hu0.le
  have hLogEqBy_183 : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hValueNonneg_25 hLogEqLogLeSubOneOfPos_3 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [hLogEqBy_67, h2, h3, hPowIdentity_80]
  have hnb : ((naturalInProof_16 + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((naturalInProof_16 + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [hNatural_4]; push_cast
      have := mul_le_mul_of_nonneg_right hLe_53 hPowEqPowNonneg
      linarith
    calc ((naturalInProof_16 + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 hLogIdentity_64 hLogEqLogNonneg_4 (mul_nonneg hValueNonneg_25 hPowEqPowNonneg)
      _ = ℓ ^ (c + 2) := by ring
  have hE2Impl : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := hEqImpl.trans hExpEqBy_2
  have hLogHeightSucc := (matrixLePow_6 (c := c) (c' := c') (hPowEqBy_3 := hPowEqBy_3) hu0.le hPowOneIdentity (by linarith) hE0.le hIndepGt_2
    (mul_nonneg (Nat.cast_nonneg k) hLogEqLogNonneg_4) hLogEqBy_183 hValueNonneg_25 (hContinuousEqContinuousConst.trans hPowOneIdentity)).trans (hTleImpl (c' + hPowEqBy_3 + c + 5) KerIsOfFinAddOrderRangeKerData (by omega))
  have primeCondition_24 := powLeMul_6 (β := T ^ hPowEqBy_3) (by linarith) hu0 (hLtOfLtOfLeIdentity hPowEqBy_3).le hE0.le hE2Impl
    (logNumberField_3 (a + c + 2) (by omega))
  have hZLePow : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (powBoundInProof_275 (by linarith) hE0.le hE2Impl).trans (le_of_eq (by rw [hT, hbT]))
  have hMulEqBy_110 : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right hMulIdentity_68 hu0.le
    linarith
  have htop' : 4 * ((m : ℝ) ^ 2 * (T ^ hPowEqBy_3 * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ hPowEqBy_3 * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ hPowEqBy_3 * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ hPowEqBy_3 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ hPowEqBy_3 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (hLtOfLtOfLeIdentity hPowEqBy_3).le
  have naturalInProof_40 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (hLogBound_41.trans hLogEqLogLeSubOneOfPos_3) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have hIndepGt : T ≤ T ^ KerIsOfFinAddOrderRangeKerData := hLogEqLeTrans_5 KerIsOfFinAddOrderRangeKerData (by omega)
  have hEBound : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hT0Impl (hLogEqLeTrans_5 A hA1)
  have hAddEqLeTrans : (T ^ hPowEqBy_3)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (hLtOfLtOfLeIdentity _) (hTleImpl _ _ (by omega))
  have hPowEqBy_46 : (T ^ KerIsOfFinAddOrderRangeKerData / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hPowEqPowLePowRight_15
  obtain ⟨sc, hDepthLe_8, hMulIdentity_26, hSubalgebraIdentity_9, hPowEqBy_5, hDepthLe_7, hMvPolynomialIdentity_26, hDepthLe_5, hDepthLe_6⟩ := existsPowNonneg ω floorNatCast (by omega)
    naturalInProof_40 (by linarith) hIndepGt (inv_pos.2 (hLtOfLtOfLeIdentity A)) hEBound (inv_pos.2 (hLtOfLtOfLeIdentity hPowEqBy_3)) hAddEqLeTrans hPowEqBy_46
  obtain ⟨sc₁, hSubNeSubNeZero_2, hH1NeZero, hEncardEqLtOfLeOfLt, lamInProof_79, hFderivLeP, hLeTransIdentity_5, depthLe_4, hByIdentity_4⟩ := existsPowNonneg ω floorNatCast le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) hIndepGt (inv_pos.2 (hLtOfLtOfLeIdentity A)) hEBound
    (inv_pos.2 (hLtOfLtOfLeIdentity hPowEqBy_3)) hAddEqLeTrans hPowEqBy_46
  obtain ⟨g, hHIdentity, hEqInProof_45, hToNatIdentity⟩ : ∃ g : TendstoFinsetSumCondition, g.β = T ^ hPowEqBy_3 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ hPowEqBy_3, η, K, hLtOfLtOfLeIdentity hPowEqBy_3, hValueNonneg_21, hLe_62⟩, rfl, rfl, rfl⟩
  have hCardEqBy_6 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ hPowEqBy_3 → (T ^ hPowEqBy_3 * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → SubringOrderExponentTestData j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold SubringOrderExponentTestData
    rw [hToNatIdentity, hEqInProof_45, hHIdentity, hDepthLe_5, hDepthLe_8, hDepthLe_6, Nat.floor_natCast]
    exact ⟨hENNRealEqBy_3.trans h1, expInProof_157.trans h1, h2, h3.trans hToRealEqBy, h3.trans hPowBound_107, rfl, consValFinOne.negLeNegTransLt h4, le_rfl⟩
  have hAddLeFoldl : ∀ j : ℕ, j ≤ A → (T ^ hPowEqBy_3 * T) ^ j ≤ T ^ W → ParWidthFactorialBoundTestData j sc g := fun j hj h3 => by
    unfold ParWidthFactorialBoundTestData
    rw [hPowEqBy_5, hHIdentity, hDepthLe_7, hSubalgebraIdentity_9]
    refine ⟨⟨inv_anti₀ (hLtOfLtOfLeIdentity j) (hTleImpl _ _ hj), le_rfl⟩, hCardEqBy_6 j T le_rfl (hTleImpl _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (hLtOfLtOfLeIdentity j) (hTleImpl _ _ (by omega))
  have sumCondition_5 : T ≤ T ^ A := hLogEqLeTrans_5 A hA1
  have hPowEqPowMul_6 : (T ^ A) ^ cH ≤ T ^ hPowEqBy_3 := by rw [← pow_mul]; exact hTleImpl _ _ (by omega)
  have hPowIdentity_136 : SubringOrderExponentTestData cH sc g (T ^ A) :=
    hCardEqBy_6 cH (T ^ A) sumCondition_5 hPowEqPowMul_6 hdimLe
      (inv_anti₀ (pow_pos (hLtOfLtOfLeIdentity A) cH) (by rw [← pow_mul]; exact hTleImpl _ _ (by omega)))
  have hPowEqLeSelfPow_41 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ hPowEqOneLePow_19 (by omega)
  have hPowEqPowPos_3 : ∀ j : ℕ, 0 ≤ (T ^ hPowEqBy_3 * T) ^ j := fun j => (pow_pos (mul_pos (hLtOfLtOfLeIdentity hPowEqBy_3) hT0Impl) j).le
  have hPowEqPowPos_18 : 0 ≤ (T ^ hPowEqBy_3 * T ^ A) ^ cH := (pow_pos (mul_pos (hLtOfLtOfLeIdentity hPowEqBy_3) (hLtOfLtOfLeIdentity A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      naturalInProof_16 := naturalInProof_16,
      k := k,
      T' := T ^ A,
      n_eq := hMulIdentity_26, n₁ := hH1NeZero, ω₁ := hSubNeSubNeZero_2.trans hDepthLe_8.symm, T₁ := hEncardEqLtOfLeOfLt.trans hSubalgebraIdentity_9.symm,
      e₁ := lamInProof_79.trans hPowEqBy_5.symm, τ₁ := hFderivLeP.trans hDepthLe_7.symm, G₁ := hLeTransIdentity_5.trans hMvPolynomialIdentity_26.symm,
      lo₁ := depthLe_4.trans hDepthLe_5.symm, Y₁ := hByIdentity_4.trans hDepthLe_6.symm, hMBound_3 := hDescFactorial, hLe_19 := hLe_53,
      powBoundInProof_17 := by rw [hDepthLe_6, hDepthLe_5]; linarith,
      depthLe := hAddLeFoldl c' (by omega) hP1,
      hLogLeSqrt := by rw [hDepthLe_6]; exact hLogBound_41,
      hMBound_2 := hLogEqLogLeSubOneOfPos_3, hPowLeM_2 := hContinuousEqContinuousConst,
      hLe_3 := by rw [hEqInProof_45]; exact hPowEqBy_14,
      hPowLeExp := by rw [hEqInProof_45]; exact hDepthLe_10,
      hExpBound_4 := by rw [hHIdentity, hEqInProof_45, hToNatIdentity]; exact htop',
      hPowBound_22 := by rw [hSubalgebraIdentity_9]; exact logNumberField_3 c' (by omega),
      hPowBound_25 := by rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9]; exact hXLePow_3 _ (hPowEqPowPos_3 c') (hP1.trans hPowEqLeSelfPow_41),
      hLogLePow_4 := hLogEqBy_67,
      hPowLeAdjoinMembership := fun n _ => by
        rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9]
        exact ⟨(hMatrixBoundIdentity _ (hPowEqPowPos_3 c') hP1).trans (hqleImpl _ _ (by omega)), hExpEqExpLog_3.trans (hqleImpl _ _ (by omega))⟩,
      depthLe_3 := hAddLeFoldl subalgebraMatrixOfReal (by omega) hP2,
      hSubalgebraBound := by rw [hSubalgebraIdentity_9]; exact hLogLePow_13,
      monotoneLe_2 := by rw [hToNatIdentity]; exact hKL,
      hExpLeMul := by rw [hEqInProof_45, hSubalgebraIdentity_9]; exact hVrEqExp,
      hBBound := by rw [hHIdentity, hSubalgebraIdentity_9]; exact hTaylorOne,
      hPowLeNatural_2 := by rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9]; exact (hMatrixBoundIdentity _ (hPowEqPowPos_3 subalgebraMatrixOfReal) hP2).trans (hqleImpl _ _ (by omega)),
      powLeCur := by omega,
      hLogBound_20 := by rw [hSubalgebraIdentity_9]; exact hLogEqBy_183,
      hPowBound_33 := by
        rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9, pow_mul (T ^ hPowEqBy_3 * T) subalgebraMatrixOfReal]
        exact hXLePow_3 _ (pow_nonneg (hPowEqPowPos_3 subalgebraMatrixOfReal) _) (pow_le_pow_left₀ (hPowEqPowPos_3 subalgebraMatrixOfReal) hP2 _),
      addBoundLeMul := by
        rw [hHIdentity]; exact (pow_le_pow_left₀ hu0.le hPowOneIdentity _).trans (hTleImpl _ _ (by omega)),
      coeffHeightLePow := by rw [hHIdentity, hEqInProof_45, hMvPolynomialIdentity_26]; exact hLogHeightSucc,
      depth_le := by rw [hHIdentity, hEqInProof_45, hSubalgebraIdentity_9]; exact primeCondition_24,
      hLe_28 := by rw [hSubalgebraIdentity_9]; exact sumCondition_5,
      hLe_30 := by rw [hPowEqBy_5],
      depthLe_2 := hPowIdentity_136,
      hPowBound_29 := by rw [hHIdentity, hMvPolynomialIdentity_26]; exact hdimLe.trans hPowIdentity_111,
      hPowBound_23 := by rw [hDepthLe_7]; exact inv_anti₀ (pow_pos (hLtOfLtOfLeIdentity A) cH) hPowEqPowMul_6,
      hLe_29 := by rw [hHIdentity, hDepthLe_7],
      hPowBound_27 := by rw [hDepthLe_6, hHIdentity]; exact hXLePow_3 _ hPowEqPowPos_18 (hdimLe.trans hPowEqLeSelfPow_41),
      hPowLeNatural := by rw [hDepthLe_6, hHIdentity]; exact (hMatrixBoundIdentity _ hPowEqPowPos_18 hdimLe).trans (hqleImpl _ _ (by omega)),
      sBound_2 := by rw [hEqInProof_45, hSubalgebraIdentity_9]; exact hZLePow,
      hLogLeAdd := by rw [hEqInProof_45]; exact logInProof_150,
      realInProof_17 := by rw [hEqInProof_45]; exact hByIdentity_6,
      hLogLePow_6 := hnb,
      logBound_34 := by rw [hSubalgebraIdentity_9]; exact hLogBound_37,
      hExpBound_2 := by rw [hEqInProof_45]; exact hExpIdentity_10,
      hMulBound_20 := by rw [hSubalgebraIdentity_9]; exact hMulEqBy_110 }, hℓ.le⟩

end ZeroFreeHalfPlane
