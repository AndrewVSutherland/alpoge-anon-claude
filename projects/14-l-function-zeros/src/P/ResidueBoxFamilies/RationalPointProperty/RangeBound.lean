module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.PowRpowInvNatCastRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem lamIdentityLePow {Θ CsImpl m κ lamIdentity lamIdentity_147 : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ CsImpl) (hAddBound_35 : CsImpl + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (hMBound_6 : m ≤ Θ) (hOneStrictBound_3 : 1 ≤ κ) (hLe_51 : κ ≤ Θ) (hLamIdentityNonneg : 0 ≤ lamIdentity) (hGLeLamIdentity : lamIdentity ≤ Θ) (hAlgebraMapNeZero : 0 ≤ lamIdentity_147)
    (hl : lamIdentity_147 ≤ Θ ^ 2) : κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * lamIdentity_147) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hLogEqAddNonneg : 0 ≤ lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * lamIdentity_147 := by positivity
  have h1 : (CsImpl + 2) * m ≤ Θ * Θ := mul_le_mul hAddBound_35 hMBound_6 (by linarith) (by linarith)
  have h2 : (CsImpl + 2) * lamIdentity_147 ≤ Θ * Θ ^ 2 := mul_le_mul hAddBound_35 hl hAlgebraMapNeZero (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have hinImpl : lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * lamIdentity_147 ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hLe_51 (by linarith) (by linarith) (by linarith)
  have h6Impl : κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * lamIdentity_147) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 hinImpl hLogEqAddNonneg (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneStrictBound_2
  have h8Impl : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have e3Impl : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem logBound {T h : ℝ} (hT : 10 ^ 10 ≤ T) (intermediateFieldInProof_131 : T ≤ h) (hw : ∃ ω : TotalDegreeRegularCondition, (h * T) ^ 1260 ≤ ω.Λ) :
    ElimBoundHRData ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := by linarith
  have hhT : T * T ≤ h * T := mul_le_mul_of_nonneg_right intermediateFieldInProof_131 hT0Impl.le
  have hTT : T ≤ T * T := le_mul_of_one_le_left hT0Impl.le coefficientNormInProof
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * T := by linarith
  have hT2Impl : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans hTT hhT) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) hhT 9
    linarith
  · rw [one_div]; exact inv_anti₀ hT0Impl (by rw [sq]; exact hTT)
  · exact inv_le_one_of_one_le₀ coefficientNormInProof
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem powBoundInProof_661 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (intermediateFieldInProof_131 : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have h8Impl : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) intermediateFieldInProof_131 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have listHeightLog : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left h8Impl listHeightLog
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem addLePow_77 {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (algebraMapInProof_146 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (hL0Impl : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ algebraMapInProof_146 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem powBoundInProof_825 {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem subringLeR {ϖ subringInProof_27 aevalMembership Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (hSubringNonneg : 0 ≤ subringInProof_27) (toExtInProof_20 : subringInProof_27 ≤ Θ ^ 7) (hAevalMembershipNonneg : 0 ≤ aevalMembership)
    (hAevalMembershipLeOne : aevalMembership ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * subringInProof_27 + 4 * aevalMembership + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hTwoEqPowLeOne : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * subringInProof_27 + 4 * aevalMembership + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * subringInProof_27 + 4 * aevalMembership + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * subringInProof_27 + 4 * aevalMembership + 6) = ϖ * (4 * subringInProof_27 + 4 * aevalMembership + 2) + 4 * ϖ := by ring
  linarith

theorem subringLePow_4 {T subringAevalMembership subringInProof_27 aevalMembership Θ : ℝ} (hT : 100 ≤ T) (hTBound_8 : subringAevalMembership ≤ T) (toExtInProof_20 : subringInProof_27 ≤ Θ ^ 7) (hAevalMembershipLeOne : aevalMembership ≤ 1)
    (hPowLeT_4 : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : subringAevalMembership + 4 * subringInProof_27 + 4 * aevalMembership + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem subalgebraLeS {LinearIndependentEvalCondition SizedSubringUnivDescPochhammerClass V subalgebraInProof_9 CharZeroSubmoduleCondition T h S : ℝ} (hValueNonneg_139 : 0 ≤ LinearIndependentEvalCondition) (hTBound_13 : LinearIndependentEvalCondition ≤ T) (hDz : SizedSubringUnivDescPochhammerClass ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (lastInProof_6 : subalgebraInProof_9 ≤ T ^ 2) (hPowBound_77 : CharZeroSubmoduleCondition ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * SizedSubringUnivDescPochhammerClass + V + subalgebraInProof_9 + CharZeroSubmoduleCondition) (hS : 10 * (h * T ^ 16) ≤ S) : LinearIndependentEvalCondition * (10 * SizedSubringUnivDescPochhammerClass + V + subalgebraInProof_9 + CharZeroSubmoduleCondition) ≤ S := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hinImpl : 10 * SizedSubringUnivDescPochhammerClass + V + subalgebraInProof_9 + CharZeroSubmoduleCondition ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : LinearIndependentEvalCondition * (10 * SizedSubringUnivDescPochhammerClass + V + subalgebraInProof_9 + CharZeroSubmoduleCondition) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul hTBound_13 hinImpl h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem logBound_123 {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (hZImpl : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hTwoEqPowLeOne : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h8Impl : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have h9Impl : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left h8Impl (by linarith)
  have h10Impl : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem exceptionalLeErr {SizedSubringUnivDescPochhammerClass LinearIndependentEvalCondition A B subalgebraInProof_9 CharZeroSubmoduleCondition T inrInl Θ : ℝ} (hDz : SizedSubringUnivDescPochhammerClass ≤ T ^ 14) (hP : LinearIndependentEvalCondition * A ≤ B)
    (hX1 : LinearIndependentEvalCondition * subalgebraInProof_9 ≤ Θ * T ^ 2) (hX2 : LinearIndependentEvalCondition * CharZeroSubmoduleCondition ≤ Θ * T ^ 13) (hPowBound_77 : CharZeroSubmoduleCondition ≤ T ^ 13) (hPowBound_3 : Θ ≤ T)
    (hT : 100 ≤ T) (isPreconnectedInProof_12 : T ^ 15 ≤ inrInl) : 10 * SizedSubringUnivDescPochhammerClass + LinearIndependentEvalCondition * (A + subalgebraInProof_9 + CharZeroSubmoduleCondition) + CharZeroSubmoduleCondition ≤ B + inrInl := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hPowBound_3 (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right hPowBound_3 (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have a4Impl : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have ackBound_2 : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have e3Impl : T * T ^ 14 = T ^ 15 := by ring
  have e4 : LinearIndependentEvalCondition * (A + subalgebraInProof_9 + CharZeroSubmoduleCondition) = LinearIndependentEvalCondition * A + LinearIndependentEvalCondition * subalgebraInProof_9 + LinearIndependentEvalCondition * CharZeroSubmoduleCondition := by ring
  have ackBound_3 : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem rangeBound_5 {Θ T LinearIndependentEvalCondition subringMvPolynomial_2 m ϖ : ℝ} (hΘ : 100 ≤ Θ) (hT0Impl : 0 < T) (hPowBound_3 : (Θ ^ 4) ^ 50 ≤ T) (hValueNonneg_139 : 0 ≤ LinearIndependentEvalCondition)
    (hCuImpl : LinearIndependentEvalCondition ≤ Θ) (hMBound_6 : m ≤ Θ) (hAddNonneg_3 : 0 ≤ subringMvPolynomial_2 * (m + 1)) (hCm : subringMvPolynomial_2 * (m + 1) ≤ Θ * (2 * Θ))
    (hValueNeZero_16 : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    LinearIndependentEvalCondition * (subringMvPolynomial_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have hInvPosIdentity : 0 < T⁻¹ := inv_pos.mpr hT0Impl
  have hPowBound_122 : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hValueNeZero_16 hT0Impl]; linarith
  have hA0Impl : 0 ≤ subringMvPolynomial_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ subringMvPolynomial_2 * (m + 1) * T⁻¹ := mul_nonneg hAddNonneg_3 hInvPosIdentity.le
    linarith
  have hAevalMembershipLeOne : subringMvPolynomial_2 * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right hCm hInvPosIdentity.le
  have hA : subringMvPolynomial_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : LinearIndependentEvalCondition * (subringMvPolynomial_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul hCuImpl hA hA0Impl (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hInvPosIdentity.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have b1Impl : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have b2Impl : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 hInvPosIdentity.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have coefficientNormInProof : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hPowBound_3 (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add hT0Impl]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right coefficientNormInProof hInvPosIdentity.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end ArtinLSeries.Base.PowRpowInvNatCastRpowNegOneTheory
