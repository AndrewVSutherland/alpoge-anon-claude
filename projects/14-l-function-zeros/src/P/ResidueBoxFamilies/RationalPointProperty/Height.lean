module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.RationalPointApproximation.FamilyOperations.OneLeLog
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2
public import P.ResidueBoxFamilies.OrderReduction.RationalPointGtSqrt
public import P.ResidueBoxFamilies.RationalPointProperty.ClassesSetoid
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound
public import P.RationalPointApproximation.StepIntegrals.UnpairPairLeAevalMembership
public import P.ResidueBoxFamilies.RationalPointProperty.RangeBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

set_option maxHeartbeats 800000 in
theorem heightImpl (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∃ C : ℕ, ∀ InrInlCondition : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N → (R : ℝ) ≤ toNNRealInProof_12 h * Θ ^ InrInlCondition →
      RationalPointInProof (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (Θ ^ (InrInlCondition + C))
        (C * toNNRealInProof_12 h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨subringMvPolynomial_2, hByIdentity_182, hf⟩ := ClassesPropDecidableTheory.logBound_395
  obtain ⟨LinearIndependentEvalCondition, hMPos_6, hu⟩ := RampProfiles.HsoneDivLtDivOfPosRightTheory.unpairPairLeAevalMembership
  refine ⟨0, fun ce _ CsImpl _ => ⟨⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20, fun InrInlCondition => ⟨InrInlCondition + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 toNatInProof_18 hR
  have subfieldInvFun : ((⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20 : ℕ) : ℝ) = (⌈subringMvPolynomial_2⌉₊ : ℝ) + 18 * (⌈LinearIndependentEvalCondition⌉₊ : ℝ) + CsImpl + 20 := by
    push_cast; ring
  have hValueNonneg_105 : subringMvPolynomial_2 ≤ (⌈subringMvPolynomial_2⌉₊ : ℝ) := Nat.le_ceil subringMvPolynomial_2
  have hValueNonneg_139 : LinearIndependentEvalCondition ≤ (⌈LinearIndependentEvalCondition⌉₊ : ℝ) := Nat.le_ceil LinearIndependentEvalCondition
  have hn1 : (0 : ℝ) ≤ (⌈subringMvPolynomial_2⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈LinearIndependentEvalCondition⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (CsImpl : ℝ) := Nat.cast_nonneg _
  have realInProof_72 := hS.realInProof_20
  rw [subfieldInvFun] at realInProof_72
  have hMPos_3 : subringMvPolynomial_2 ≤ Θ := by linarith
  have hMulIdentity_511 : 18 * LinearIndependentEvalCondition ≤ Θ := by linarith
  have hAddBound_35 : (CsImpl : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hPowNonnegIdentity : ∀ k : ℕ, k ≤ InrInlCondition + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hS.hPowBound_11
  have ncardInProof_5 : ∀ k : ℕ, k ≤ InrInlCondition + 1300 → sc.T ^ k ≤ sc.T ^ (InrInlCondition + 1300) := fun k hk =>
    pow_le_pow_right₀ coefficientNormInProof hk
  have intermediateFieldInProof_131 : sc.T ≤ h := (show sc.T ≤ sc.T ^ (InrInlCondition + 1300) by simpa using ncardInProof_5 1 (by omega)).trans hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := by linarith
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have logInProof_166 : Real.log (h * sc.T) ≤ Θ := hS.hLogBound_11
  have hLogEqLogNonneg_27 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogBound_42 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hh1Impl)) logInProof_166
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hPowBound_3 : Θ ≤ sc.T := by simpa using hPowNonnegIdentity 1 (by omega)
  have hTBound_3 : Θ ^ 2 ≤ sc.T := hPowNonnegIdentity 2 (by omega)
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T := hPowNonnegIdentity 3 (by omega)
  have hAddEqBy_182 : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have hSqrtBound_4 : Θ ^ 5 ≤ sc.T := hPowNonnegIdentity 5 (by omega)
  have hExpBound_10 : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (toNNRealInProof_12 h : ℝ) = 2 / 5 * h := by
    rw [toNNRealInProof_12, Real.coe_toNNReal _ (by positivity)]
  have hOneStrictBound_5 : (1 : ℝ≥0) ≤ toNNRealInProof_12 h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have hToNNRealIdentity_8 : (1 : ℝ) ≤ toNNRealInProof_12 h := by exact_mod_cast hOneStrictBound_5
  have hValueNeZero_16 : (0 : ℝ) < toNNRealInProof_12 h := by linarith
  have hSqrt_4 : (toNNRealInProof_12 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have hByIdentity_51 : 1 / (toNNRealInProof_12 h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hValueNeZero_16 hT0Impl, hϖ]; linarith
  have hDivLeOneIdentity_6 : 1 / (toNNRealInProof_12 h : ℝ) ≤ 1 := by rw [div_le_one hValueNeZero_16]; exact hToNNRealIdentity_8
  have hByIdentity_8 : sc.T ≤ 3 * (toNNRealInProof_12 h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hMBound_6 : (m : ℝ) ≤ Θ := hS.realInProof_9
  have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
  have hByIdentity_301 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have hOneDivIdentity_3 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.cardDepLe]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hOneDivIdentity_3
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.hPowIdentity]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hByIdentity_301
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hGLeLamIdentity : Real.log N ≤ Θ := hS.expBound_3
  have hLamIdentityNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hPowEqOneLePow_40 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  have hLogEqLogNonneg_87 : 0 ≤ Real.log (κ * m) := Real.log_nonneg hPowEqOneLePow_40
  have hLogEqBy_123 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul hLe_51 hMBound_6 (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have hMPos_4 := PowRpowInvNatCastRpowNegOneTheory.lamIdentityLePow hΘ hn3 hAddBound_35 hm1 hMBound_6 hOneStrictBound_3 hLe_51 hLamIdentityNonneg hGLeLamIdentity hLogEqLogNonneg_87 hLogEqBy_123
  have hLogEqBy_20 : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (CsImpl : ℝ) + 2) hLogEqLogNonneg_87
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (CsImpl : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, hSqrtIdentity⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have hPowEqMul_4 : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1 := by
    rw [hSqrtIdentity]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hSqrtIdentity]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1)
  have hPowBound_104 : σ ≤ Θ ^ 3 := by
    rw [hSqrtIdentity]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hMPos_4
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have cardInProof_130 : σ ≤ sc.T := hPowBound_104.trans hPowEqLeTrans
  have hPowEqLeSelfPow_27 : σ ≤ sc.T ^ 2 := cardInProof_130.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hcard : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ σ ^ 2 := by
    rw [hPowEqMul_4]
    have := FloorNonnegCardPiFinsetTheory.logBound_35 CsImpl 𝓔 N hS.m_pos hByIdentity_301 toNatInProof_18
    linarith
  have hLogEqBy_144 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 coefficientNormInProof)
  have hLogEqBy_157 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) hT0Impl) (mul_le_mul_of_nonneg_right cardInProof_130 hT0Impl.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul hT0Impl.ne' hT0Impl.ne'
    linarith
  have hAddLeFoldl : ElimBoundHRData ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    PowRpowInvNatCastRpowNegOneTheory.logBound hExpBound_10 intermediateFieldInProof_131 ⟨sc.ω, (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans hS.isDedekindDomainNeIsIntegral.hPowBound⟩
  have hCm : subringMvPolynomial_2 * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul hMPos_3 (by linarith) (by positivity) (by linarith)
  have hAddNonneg_3 : 0 ≤ subringMvPolynomial_2 * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have subgroupEquiv_25 : subringMvPolynomial_2 * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨subringInProof_27, hNeZeroIffExists_14⟩ : ∃ subringInProof_27 : ℝ, subringInProof_27 = subringMvPolynomial_2 * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨SizedSubringUnivDescPochhammerClass, hLogInProof_20⟩ : ∃ SizedSubringUnivDescPochhammerClass : ℝ, SizedSubringUnivDescPochhammerClass = subringMvPolynomial_2 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨aevalMembership, hAevalMembership_3⟩ : ∃ aevalMembership : ℝ, aevalMembership = subringMvPolynomial_2 * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have hSubringNonneg : 0 ≤ subringInProof_27 := by
    rw [hNeZeroIffExists_14]; exact mul_nonneg (mul_nonneg hAddNonneg_3 (by linarith)) (by linarith)
  have toExtInProof_20 : subringInProof_27 ≤ Θ ^ 7 := by
    rw [hNeZeroIffExists_14]; exact PowRpowInvNatCastRpowNegOneTheory.addLePow_77 hΘ hAddNonneg_3 subgroupEquiv_25 (by linarith) hPowBound_104 hLogEqBy_144 hLogEqBy_157
  have hLogBound_44 : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have hLogEqLogNonneg_40 : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [hLogBound_44]; linarith
  have h9Impl : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have hPowBound_77 : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [hLogBound_44]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left h9Impl (by positivity)
      _ = sc.T ^ 13 := by ring
  have hLogEqMulNonneg_3 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) hLogEqLogNonneg_40
  have hAddEqBy_149 : subringMvPolynomial_2 * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have hByIdentity_321 : 0 ≤ SizedSubringUnivDescPochhammerClass := by
    rw [hLogInProof_20, mul_assoc]; exact mul_nonneg hAddNonneg_3 hLogEqMulNonneg_3
  have hDz : SizedSubringUnivDescPochhammerClass ≤ sc.T ^ 14 := by
    rw [hLogInProof_20]
    calc subringMvPolynomial_2 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (subringMvPolynomial_2 * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul hAddEqBy_149 hPowBound_77 hLogEqMulNonneg_3 (by positivity)
      _ = sc.T ^ 14 := by ring
  have hInvPosIdentity : 0 < sc.T⁻¹ := inv_pos.mpr hT0Impl
  have hMulInvCancelIdentity : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
  have hAevalMembershipNonneg : 0 ≤ aevalMembership := by rw [hAevalMembership_3]; exact mul_nonneg hAddNonneg_3 hInvPosIdentity.le
  have hAevalMembershipEqBy : aevalMembership ≤ 1 := by
    rw [hAevalMembership_3]
    calc subringMvPolynomial_2 * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right hAddEqBy_149 hInvPosIdentity.le
      _ = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hPowEqPowBound_21 : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := PowRpowInvNatCastRpowNegOneTheory.powBoundInProof_661 hExpBound_10 intermediateFieldInProof_131
  have hPowEqPowSucc_6 : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ coefficientNormInProof (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) hh1Impl).trans
        (le_mul_of_one_le_left (mul_nonneg listHeightLog.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : ProjectiveLineCones.SpecAlgebraicClosureCarrier, RationalPointInProof (famInProof (w := w) m v (matrixInProof_47 𝓔 N)) subringInProof_27 SizedSubringUnivDescPochhammerClass aevalMembership ∧
      submoduleInProof_46 (famInProof (w := w) m v (matrixInProof_47 𝓔 N)) ≤ m * σ := by
    intro v
    rw [hNeZeroIffExists_14, hLogInProof_20, hAevalMembership_3]
    refine hf w hAddLeFoldl v (matrixInProof_47 𝓔 N) σ hσ1 hPowEqLeSelfPow_27 hcard ?_ ?_
    · rw [← hNeZeroIffExists_14]; exact toExtInProof_20.trans ((hPowNonnegIdentity 7 (by omega)).trans (le_self_pow₀ coefficientNormInProof (by norm_num)))
    · rw [← hLogInProof_20]; exact hDz.trans (hPowEqPowSucc_6.trans hPowEqPowBound_21)
  have hNatCastMemIdentity : (toNNRealInProof_12 h : ℝ) * Θ ^ (⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20) ≤ R := hS.hMulBound_2
  have hPowEqPowLePowRight_219 : Θ ^ 8 ≤ Θ ^ (⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hPowLeT_4 : Θ ^ 8 ≤ sc.T := hPowNonnegIdentity 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20) := one_le_pow₀ hOneStrictBound_2
    exact (one_le_mul_of_one_le_of_one_le hToNNRealIdentity_8 a).trans hNatCastMemIdentity
  have hPowIdentity_693 : Θ ^ InrInlCondition ≤ sc.T := hPowNonnegIdentity InrInlCondition (by omega)
  have hTBound_8 : (R : ℝ) / toNNRealInProof_12 h ≤ Θ ^ InrInlCondition := by
    rw [div_le_iff₀ hValueNeZero_16]; linarith
  have hMulIdentity_473 : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul hSqrt_4 hPowIdentity_693 (by positivity) (by linarith))
  have hLogEqLogNonneg_106 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have hLogEqBy_272 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos listHeightLog hT0Impl).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have integerInProof_27 : (R : ℝ) * Real.log (6 * R) / toNNRealInProof_12 h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / toNNRealInProof_12 h = (R / toNNRealInProof_12 h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (hTBound_8.trans hPowIdentity_693) (by linarith) hLogEqLogNonneg_106 (by linarith)
  have realInProof_32 : (0 : ℝ) ≤ m * σ := by positivity
  have onePoint_30 : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have hCardEqBy_56 : ((m : ℝ) * σ + aevalMembership + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := PowRpowInvNatCastRpowNegOneTheory.powBoundInProof_825 onePoint_30 hAevalMembershipNonneg hAevalMembershipEqBy
  have hPowEqBy_636 : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul hMBound_6 hPowBound_104 (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ realInProof_32 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) = 10 * SizedSubringUnivDescPochhammerClass := by
    simp [Fin.sum_univ_three, artinLSeriesFilter_2, padicIntDistinct]; ring
  have hTBound_13 : LinearIndependentEvalCondition ≤ sc.T := by linarith
  have hc1 : (toNNRealInProof_12 h : ℝ) * (4 * subringInProof_27 + 4 * aevalMembership + 2) + 4 ≤ R :=
    PowRpowInvNatCastRpowNegOneTheory.subringLeR hToNNRealIdentity_8 hSubringNonneg toExtInProof_20 hAevalMembershipNonneg hAevalMembershipEqBy hΘ hPowEqPowLePowRight_219 hNatCastMemIdentity
  have hc2Impl : (R : ℝ) / toNNRealInProof_12 h + 4 * subringInProof_27 + 4 * aevalMembership + 10 ≤ sc.T ^ 2 :=
    PowRpowInvNatCastRpowNegOneTheory.subringLePow_4 hT (hTBound_8.trans hPowIdentity_693) toExtInProof_20 hAevalMembershipEqBy hPowLeT_4 hΘ
  have hV : (toNNRealInProof_12 h : ℝ) * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + aevalMembership + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul hSqrt_4 a (by positivity) listHeightLog.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : LinearIndependentEvalCondition * (∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) +
      toNNRealInProof_12 h * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 + R * Real.log (6 * R) / toNNRealInProof_12 h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine PowRpowInvNatCastRpowNegOneTheory.subalgebraLeS (by linarith) hTBound_13 hDz hV integerInProof_27 hPowBound_77 hT hh1Impl ?_ hPowEqPowBound_21
    have a : 0 ≤ (toNNRealInProof_12 h : ℝ) * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / toNNRealInProof_12 h :=
      div_nonneg (mul_nonneg (by positivity) hLogEqLogNonneg_106) hValueNeZero_16.le
    linarith
  have hInjBound := (hu w hAddLeFoldl (toNNRealInProof_12 h) hOneStrictBound_5 R (fun v => famInProof (w := w) m v (matrixInProof_47 𝓔 N)) (fun _ => SizedSubringUnivDescPochhammerClass)
    hSubringNonneg hAevalMembershipNonneg realInProof_32 (fun _ => hByIdentity_321) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 hc2Impl hc3).1
  have hA3 : aevalMembership + sc.T⁻¹ + 1 / (toNNRealInProof_12 h : ℝ) ≤ 3 := by linarith
  have hA0Impl : 0 ≤ aevalMembership + sc.T⁻¹ + 1 / (toNNRealInProof_12 h : ℝ) := by
    have : 0 ≤ 1 / (toNNRealInProof_12 h : ℝ) := by positivity
    linarith
  have hPolynomialEqZero_3 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have hLogEqBy_195 : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [hPolynomialEqZero_3]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, hMBound_6, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact PowRpowInvNatCastRpowNegOneTheory.addLePow_77 hΘ (by positivity) a (by linarith) hPowBound_104 hLogEqBy_144 hLogEqBy_157
  have hAevalMembershipEqBy_2 : LinearIndependentEvalCondition * (aevalMembership + sc.T⁻¹ + 1 / (toNNRealInProof_12 h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left hA3 (by linarith : (0 : ℝ) ≤ LinearIndependentEvalCondition)
    linarith
  have hAlgebraMapEqIntermediateField : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [hPolynomialEqZero_3]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hT2Impl : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
  have sqrtInProof_23 : 3 * ((R : ℝ) / toNNRealInProof_12 h) + LinearIndependentEvalCondition * (aevalMembership + sc.T⁻¹ + 1 / (toNNRealInProof_12 h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have unpairPair_7 : 3 * ((R : ℝ) / toNNRealInProof_12 h) + LinearIndependentEvalCondition * (aevalMembership + sc.T⁻¹ + 1 / (toNNRealInProof_12 h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := hPowNonnegIdentity 7 (by omega)
    linarith
  have hRangeEqSumNonneg : 0 ≤ ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) := by
    rw [hsum]; linarith
  have hDrestrict : ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) +
      LinearIndependentEvalCondition * (toNNRealInProof_12 h * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 + R * Real.log (6 * R) / toNNRealInProof_12 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) ≤
        LinearIndependentEvalCondition * ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) :=
      le_mul_of_one_le_left hRangeEqSumNonneg hMPos_6
    have e : LinearIndependentEvalCondition * (∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) +
        toNNRealInProof_12 h * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 + R * Real.log (6 * R) / toNNRealInProof_12 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        LinearIndependentEvalCondition * ∑ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * (fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => SizedSubringUnivDescPochhammerClass) (artinLSeriesFilter_2 i) +
        LinearIndependentEvalCondition * (toNNRealInProof_12 h * ((m : ℝ) * σ + aevalMembership + 1) ^ 2 + R * Real.log (6 * R) / toNNRealInProof_12 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have hCutEqMin := FamilyOperations.rationalPointUnivCard hAddLeFoldl ((5 : ℝ≥0) * (m : ℝ≥0)) hAlgebraMapEqIntermediateField hσ1 hPowEqLeSelfPow_27 hcard sqrtInProof_23 unpairPair_7 hDrestrict hInjBound
  unfold mulNotMemNonunits MvPolynomialIsHomogeneousCondition
  refine FamilyOperations.rationalPoint hCutEqMin ?_ ?_ ?_
  ·
    have hpowImpl : Θ ^ InrInlCondition * Θ ^ 8 ≤ Θ ^ (InrInlCondition + (⌈subringMvPolynomial_2⌉₊ + 18 * ⌈LinearIndependentEvalCondition⌉₊ + CsImpl + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    exact (PowRpowInvNatCastRpowNegOneTheory.logBound_123 hΘ (one_le_pow₀ hOneStrictBound_2) hTBound_8 hAevalMembershipEqBy_2 hLogEqBy_195).trans hpowImpl
  ·
    obtain ⟨K, hIntermediateFieldNonneg⟩ : ∃ K : ℝ, K = (⌈subringMvPolynomial_2⌉₊ : ℝ) + 18 * (⌈LinearIndependentEvalCondition⌉₊ : ℝ) + CsImpl + 20 := ⟨_, rfl⟩
    rw [subfieldInvFun, ← hIntermediateFieldNonneg]
    have hMulIdentity_383 : 18 * LinearIndependentEvalCondition ≤ K := by rw [hIntermediateFieldNonneg]; linarith only [hValueNonneg_139, hn1, hn3]
    have hAddIdentity_382 : (CsImpl : ℝ) + 2 ≤ K := by rw [hIntermediateFieldNonneg]; linarith only [hn1, hn2]
    have hPowIdentity_171 : (20 : ℝ) ≤ K := by rw [hIntermediateFieldNonneg]; linarith only [hn1, hn2, hn3]
    have hLogBound_98 : Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((CsImpl : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right hAddIdentity_382 (by positivity)
      have h2 : ((CsImpl : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right hAddIdentity_382 hLogEqLogNonneg_87
      linarith
    have hH0 : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul hPowIdentity_171 hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) hLogEqLogNonneg_87
      linarith
    have expInProof_149 : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneStrictBound_3 (by linarith)) hH0
    have logDiscr_22 : (κ : ℝ) * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left hLogBound_98 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨ValuationMatrixCondition, differentiableOnBall_4⟩ : ∃ ValuationMatrixCondition : ℝ, ValuationMatrixCondition = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← differentiableOnBall_4] at logDiscr_22 expInProof_149 ⊢
    have hMulPosIdentity_7 : 0 ≤ ValuationMatrixCondition := by linarith
    have hsq : ((m : ℝ) * σ + aevalMembership + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * ValuationMatrixCondition) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left logDiscr_22 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← hPowEqMul_4] at b
      linarith
    have hP : LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) * σ + aevalMembership + 1) ^ 2) ≤ K * toNNRealInProof_12 h * m ^ 2 * ValuationMatrixCondition := by
      have h0 : (0 : ℝ) ≤ toNNRealInProof_12 h * ((m : ℝ) ^ 2 * ValuationMatrixCondition) := by positivity
      have h1 : LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) * σ + aevalMembership + 1) ^ 2) ≤
          LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * (18 * ((m : ℝ) ^ 2 * ValuationMatrixCondition))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hValueNeZero_16.le) (by linarith)
      have h2 : 18 * LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) ^ 2 * ValuationMatrixCondition)) ≤ K * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) ^ 2 * ValuationMatrixCondition)) :=
        mul_le_mul_of_nonneg_right hMulIdentity_383 h0
      have e1 : LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * (18 * ((m : ℝ) ^ 2 * ValuationMatrixCondition))) = 18 * LinearIndependentEvalCondition * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) ^ 2 * ValuationMatrixCondition)) := by
        ring
      have e2 : K * ((toNNRealInProof_12 h : ℝ) * ((m : ℝ) ^ 2 * ValuationMatrixCondition)) = K * toNNRealInProof_12 h * m ^ 2 * ValuationMatrixCondition := by ring
      linarith
    have hMPos_5 : LinearIndependentEvalCondition ≤ Θ := by linarith
    have hX1 : LinearIndependentEvalCondition * ((R : ℝ) * Real.log (6 * R) / toNNRealInProof_12 h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul hMPos_5 integerInProof_27 (div_nonneg (mul_nonneg (by positivity) hLogEqLogNonneg_106) hValueNeZero_16.le) (by linarith)
    have hX2 : LinearIndependentEvalCondition * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul hMPos_5 hPowBound_77 hLogEqMulNonneg_3 (by linarith)
    rw [hsum]
    exact PowRpowInvNatCastRpowNegOneTheory.exceptionalLeErr hDz hP hX1 hX2 hPowBound_77 hPowBound_3 hT (ncardInProof_5 15 (by omega))
  ·
    rw [hAevalMembership_3, hPolynomialEqZero_3]
    exact PowRpowInvNatCastRpowNegOneTheory.rangeBound_5 hΘ hT0Impl (by rw [← pow_mul]; exact hPowNonnegIdentity 200 (by omega)) (by linarith)
      (by linarith) hMBound_6 hAddNonneg_3 hCm hValueNeZero_16 hByIdentity_8

end ArtinLSeries.Base
