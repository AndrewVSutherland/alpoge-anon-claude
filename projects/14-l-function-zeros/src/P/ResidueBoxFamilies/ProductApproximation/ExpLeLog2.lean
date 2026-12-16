module
public import P.ResidueBoxFamilies.ProductApproximation.ExpLeLog
public import P.ResidueBoxFamilies.ProductApproximation.ExistsNeZeroLog
public import P.ResidueBoxFamilies.ProductApproximation.OneBound
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxFamilies.ProductApproximation.CardBound
public import P.ResidueBoxFamilies.ProductApproximation.MatrixLeMul
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixCard
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SubmoduleSqrt
public import P.ResidueBoxFamilies.ProductApproximation.PowLeOne
public import P.ResidueBoxFamilies.ProductApproximation.PowBound2
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound7
public import P.ResidueBoxFamilies.ProductApproximation.PowLeN
public import P.ResidueBoxFamilies.ProductApproximation.CardBound2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open Classical

set_option maxHeartbeats 800000 in
theorem expLeLog_4 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {finiteIndexInProof_18 : Φ × Fin (sc.n + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν U δ δ₁ MatrixMulApplyCondition matrixE : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    PowBoundAddBoundLamSqLeData h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ carrierInProof_13 →
    RampProfiles.NeZeroMatrixToNNRealData w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) finiteIndexInProof_18 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ MatrixMulApplyCondition → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * MatrixMulApplyCondition →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ matrixE → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * matrixE → matrixE ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ carrierInProof_13 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * artinLSeriesCutOutInWeight (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ carrierInProof_13 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    ArtinLSeriesCondition_4 w sc h η sc.n (Λ := Fin N × ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀) (fun α => rangeFilter_12 η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (MatrixMulApplyCondition + sc.n * matrixE + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨hScIdentity_24, C₁, C, hcomapImpl, schemeInProof_22⟩ := expLeLog_3 hH
  obtain ⟨hPowBound_159, C₂, toBlocksInProof_2⟩ := existsMatrixCard_2 hH
  obtain ⟨matrixInProof_23, spanCondition_9⟩ := existsNeZeroLog_13
  obtain ⟨cf, hSubalgebraIdentity_5⟩ := oneBound_137
  obtain ⟨hArtinLSeriesLog, C₃, hSup⟩ := mLeLog_2 hH
  obtain ⟨hSide_5, C₄, hEInProof_25⟩ := uLeLog hH
  obtain ⟨hPowBoundMatrix, hFactorialEqBy_2⟩ := powBoundInProof_55 (matrixInProof_23 + cf + 10 ^ 6)
  refine ⟨hScIdentity_24 + hPowBound_159 + hArtinLSeriesLog + hSide_5 + hPowBoundMatrix, C₁ + C₂ + C₃ + C₄ + (matrixInProof_23 + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [hcomapImpl], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := schemeInProof_22 ce (by omega)
  obtain ⟨c₂, hS⟩ := toBlocksInProof_2 ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := hEInProof_25 ce (by omega)
  obtain ⟨diagonalInProof_6, hF⟩ := hFactorialEqBy_2 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + diagonalInProof_6 + matrixInProof_23 + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x carrierInProof_13 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ finiteIndexInProof_18 k₀ D R o ν U δ δ₁ MatrixMulApplyCondition matrixE hx hSt hN hk₀ hX argumentInProof_3
    extInProof hU2Impl hR0Impl hRBound_2 hD0 hDLeMul_2 hFinsuppAntidiag hNormEqBy_22 hONonneg_2 hOLePow realInProof_32 hValueNonneg_148 hPowLeMul_3 heInProof_3 hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 heInProof hEqBound_3 hneq he''
    hzcImpl hG hnn hN1 hN2 hh1Impl hh2Impl hNatDegreeEqNatDegreeComp hKn hIntermediateFieldNonneg
  obtain ⟨hByIdentity, he, hMulEqLeMulOfOneLeLeft_6, hMulEqLeSelfPow_2, hLtOfMulLtMulLeft, -, invLeInv, -, hPowBound_3, intermediateFieldInProof_131⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hByIdentity.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have hLogBound_42 := RpowZeroLeSqrtTheory.logBound_339 coefficientNormInProof_3
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have hEInProof_15 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hSt.hLe_14
  have hPowEqPowLePowRight_13 : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ hEInProof_15 (by omega)).trans hPowBound_3
  have hps := RpowZeroLeSqrtTheory.powBoundInProof_820 hΘ hPowEqPowLePowRight_13
  have hptImpl := RpowZeroLeSqrtTheory.powBoundInProof_538 coefficientNormInProof_3 hΘ hPowEqPowLePowRight_13
  have hPowNonnegIdentity : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hEInProof_15 hk) (by positivity)) hptImpl
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := RpowZeroLeSqrtTheory.powBoundInProof_738 coefficientNormInProof_3 (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ hEInProof_15 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have hhT : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans intermediateFieldInProof_131
  have hRingHomIdentity_10 : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hhT
  have listHeightLog : 0 < h := by linarith only [hRingHomIdentity_10]
  have hLogEqLogLeLog_58 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hRingHomIdentity_10)
  have hLogIdentity_210 : Real.log sc.T ≤ carrierInProof_13 := hLogEqLogLeLog_58.trans hSt.hT
  have hLLeY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hT0Impl (by linarith only [hMulEqLeMulOfOneLeLeft_6, hMulEqLeSelfPow_2, hLtOfMulLtMulLeft])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.hNBound
  have hNBound_8 : (sc.n : ℝ) ≤ carrierInProof_13 := RpowZeroLeSqrtTheory.cLeN (by linarith only [hLogBound_42, hLLeY]) (by positivity) hSt.oneLeMulOfOneLeOfOneLe
  have hcnImpl := RpowZeroLeSqrtTheory.cLeN (by linarith only [hLogBound_42, hLogEqLogLeLog_58]) (by positivity) hSt.hLogBound_8
  push_cast at hcnImpl
  have shortInProof_3 : C * 10 ^ 7 ≤ sc.n := by
    linarith only [hcnImpl, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) diagonalInProof_6, Nat.cast_nonneg (α := ℝ) matrixInProof_23,
      Nat.cast_nonneg (α := ℝ) cf]
  have hMatrixEqBy_53 : (matrixInProof_23 : ℝ) + cf ≤ sc.n := by
    linarith only [hcnImpl, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) diagonalInProof_6]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.hValuePos_2
  have hLe_72 : η ≤ 1 / 10000 := hSt.step.arithmeticPos
  have hLe_80 : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := hh2Impl.trans hEInProof_7
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have hcWImpl := RpowZeroLeSqrtTheory.cardIdentity_123 Φ sc.n
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  have hPowEqInvAnti_3 : (eq : ℝ) * Real.log 2 ≤ Θ := heInProof.trans hEInProof_7
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [hcomapImpl]
  have hSumMemSupport := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := RpowZeroLeSqrtTheory.powBoundInProof_592 hK0 (mul_nonneg (by positivity) hSumMemSupport) hsr hKn
  have hSubalgebraEqMulNonneg := Real.sqrt_nonneg η
  have hSqrtIdentity_2 : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (RpowZeroLeSqrtTheory.powBoundInProof_592 hK0 (mul_nonneg (by positivity) (add_nonneg hValueNonneg hSubalgebraEqMulNonneg)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact hIntermediateFieldNonneg)).1
  have hSqrtEqMulNonneg_3 : 0 ≤ o₁ sc := Real.rpow_nonneg hT0Impl.le _
  have hPowEqCoefficientNorm_4 : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := RpowZeroLeSqrtTheory.powLeOne_4 coefficientNormInProof_3 hΘ hPowEqPowLePowRight_13
  have hEInProof_12 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hPowIdentity_42 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using hPowNonnegIdentity 1 (by norm_num)
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hEInProof_16 : (sc.n : ℝ) ≤ Θ := hNBound_8.trans hEInProof_7
  have hMulEqBy_250 : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (hLogBound_42.trans hLLeY) hn0Impl, hSt.oneLeMulOfOneLeOfOneLe, hEInProof_7]
  have hPowEqPowLePowRight_101 : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [shortInProof_3, hcomapImpl, hEInProof_16]
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) coefficientNormInProof_3
  have hPowEqLeSelfPow_14 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqLogLeLog_5 : Real.log sc.T ≤ Θ := hLogIdentity_210.trans hEInProof_7
  have hOneBound_22 : η ≤ 1 := by linarith only [hLe_72]
  have hSqrtBoundIdentity_6 := RpowZeroLeSqrtTheory.sqrtBound_28 hη.le hOneBound_22
  have hClosedBallMembership : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [hValueNonneg, hValueNonneg_65, hSubalgebraEqMulNonneg]
  have hSupportMembership_2 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine hSqrtBoundIdentity_6.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (hSqrtBoundIdentity_6.trans (by linarith only [hValueNonneg, hValueNonneg_65])) (le_mul_of_one_le_left hClosedBallMembership (by linarith only [hn2]))
  have hMemNhdsIdentity : o₁ sc ≤ η := RpowZeroLeSqrtTheory.oBound_2 hη hLe_80 hSqrtEqMulNonneg_3 hPowEqCoefficientNorm_4
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    RpowZeroLeSqrtTheory.oLeSqrt hEInProof_15 (by linarith only [hn2]) (by positivity) hP hSqrtEqMulNonneg_3 hPowEqCoefficientNorm_4
  have hO1 : o₁ sc ≤ 1 := by linarith only [hMemNhdsIdentity, hOneBound_22]
  have naturalInProof_40 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨hl1Impl, hValueNonneg_33, hLLeLam⟩ := RpowZeroLeSqrtTheory.cardBound_223 Φ sc.n h₀ hh1Impl
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX argumentInProof_3 extInProof hU2Impl hR0Impl hRBound_2 hD0 hDLeMul_2
    hONonneg_2 hOLePow hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 realInProof_32 hPowLeMul_3 heInProof_3 heInProof hEqBound_3 he'' hzcImpl
  have hCardEqBy_27 : ((2 ^ (h₀ + 1) * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [hcWImpl, pow_succ]; exact RpowZeroLeSqrtTheory.addLePow_15 hΘ (by positivity) hP (by positivity) hM hn0Impl hEInProof_16
  have hEInProof_10 := MetricSpaceCountablePolynomialDep.pow (j := 40) hx (by norm_num) hCardEqBy_27
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have hPowEqBy_310 : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [extInProof, hPowNonnegIdentity 20 (by norm_num), pow_nonneg hEInProof_12 20]
  have hPowEqPowNonneg_10 : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [hU2Impl, pow_nonneg hEInProof_12 20]
  have hLeTransIdentity_24 : 0 ≤ (artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [hcomapImpl]) listHeightLog.le) (by positivity)) (by positivity)) (by linarith only [hValueNonneg_148]))
  have hEInProof_17 : (artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) ≤ h * Θ ^ 40 := by
    rw [RpowZeroLeSqrtTheory.mulIdentity_472, RpowZeroLeSqrtTheory.mulIdentity_659, hcWImpl]
    exact RpowZeroLeSqrtTheory.inrLeCard hΘ hcomapImpl shortInProof_3 hEInProof_16 (by positivity) hM listHeightLog.le hD0 hDLeMul_2 hValueNonneg_148 heInProof_3
  have hValueNonneg_85 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) hONonneg_2) (mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl.le _))
  have hPowEqCoefficientNorm_2 : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := RpowZeroLeSqrtTheory.powBoundInProof_625 coefficientNormInProof_3 hΘ hPowEqPowLePowRight_13 hONonneg_2 hOLePow
  have hSqrtEqSqrtNonneg_3 : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have hSqrtIdentity_8 : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := RpowZeroLeSqrtTheory.sqrtLeOne hP1 hKs
  have hEIdentity_8 : e'' ≤ eq := by omega
  have hEIdentity_6 : (e'' : ℝ) * Real.log 2 ≤ carrierInProof_13 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hEIdentity_8) (Real.log_nonneg one_le_two)) heInProof
  obtain ⟨e', cardInProof_134, hChartMembership_4, s₂, hA₂⟩ := hS hx hEInProof_10 (fun α => logHPos hN α) le_rfl hPowEqBy_310 hPowEqPowNonneg_10
    (by positivity) le_rfl hLeTransIdentity_24 hEInProof_17 hValueNonneg_85 hPowEqCoefficientNorm_2 hSqrtEqSqrtNonneg_3 hSqrtIdentity_8 hEIdentity_6 (by omega) hNatDegreeEqNatDegreeComp s₁
  have hAddIdentity_267 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, hChartMembership_4]
  have hLeTransIdentity_184 : e' ≤ eq := le_trans cardInProof_134 hEIdentity_8
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLeTransIdentity_184) (Real.log_nonneg one_le_two)
  have hq0Impl : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hLogIdentity_323 := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [hU2Impl, htT, hLogEqLogLeLog_5, hPowIdentity_42, pow_nonneg hEInProof_12 20, pow_nonneg hEInProof_12 40, ht0Impl]))
  have mvPolynomialOptionEquivPolynomial : sc.e ≤ (sc.T ^ matrixInProof_23)⁻¹ := he.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hLogEqBy_284 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) hAddIdentity_267)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have hz1Impl : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have hMulEqValuation : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.hNBound hneq)
    linarith only [mul_le_mul hMulEqValuation hl2Impl.le (by norm_num) (Nat.cast_nonneg eq)]
  have hCardIdentity_105 : (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (SubringOrderExponentTestData Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [hcWImpl]
  have hct := RpowZeroLeSqrtTheory.addBound_2 hΘ (by positivity) hM hn0Impl hEInProof_16 (by positivity) hP hq0Impl hPowEqInvAnti_3
  have hCardEqCardSubtypeLe : (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [hCardIdentity_105]; linarith only [hct, hPowNonnegIdentity 110 (by norm_num), ht0Impl]
  have hcardTImpl : (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans hCardEqCardSubtypeLe (by linarith only [htT, ht0Impl])
  have aevalCoeff_5 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [hPowNonnegIdentity 160 (by norm_num), htT, ht0Impl]
  have hdk := RpowZeroLeSqrtTheory.derivationMvPolynomial hΘ (by positivity) hP hLeTransIdentity_24 hEInProof_17 hRingHomIdentity_10 (hPowNonnegIdentity 41 (by norm_num))
  have hFinrankIdentity : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, ht0Impl, hPowEqLeSelfPow_14]) listHeightLog.le
  have hValueEqZero_19 : 2 ^ h₀ * ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have hClosedBallMembership : 0 ≤ 2 ^ h₀ * ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg hLeTransIdentity_24 listHeightLog.le)
    linarith only [hdk, hFinrankIdentity, hClosedBallMembership]
  have hLogLeU : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, hPowEqInvAnti_3, hLogEqLogLeLog_5, extInProof, hPowIdentity_42, hPowNonnegIdentity 20 (by norm_num), hPowNonnegIdentity 40 (by norm_num), ht0Impl]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have hTotalDegreeLePow : (matrixInProof_23 : ℝ) ≤ Θ := by linarith only [hMatrixEqBy_53, hEInProof_16, Nat.cast_nonneg (α := ℝ) cf]
  have hprodImpl : ((matrixInProof_23 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((matrixInProof_23 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [hTotalDegreeLePow, hh₀, hΘ]) hLogEqLogLeLog_5 hValueNonneg_49 (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have hLogEqBy_15 : 3 * sc.n * Real.log sc.Y + (matrixInProof_23 + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.oneLeMulOfOneLeOfOneLe, hEInProof_7, hprodImpl, extInProof, hPowIdentity_42, hPowNonnegIdentity 20 (by norm_num), hPowNonnegIdentity 40 (by norm_num), hPowNonnegIdentity 2 (by norm_num), ht0Impl]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [hU2Impl, hLogEqLogLeLog_5, hPowIdentity_42, pow_nonneg hEInProof_12 20, pow_nonneg hEInProof_12 40, ht0Impl]
  obtain ⟨s₃, hSumIdentity_5⟩ := spanCondition_9 hByIdentity mvPolynomialOptionEquivPolynomial hLogIdentity_323.1 (fun α => matrixInProof_405 h₀ (fun x => logHPos hN x) α)
    hN.h_pos hN.hOneLeR hh1Impl hLogEqBy_284 hqz hz1Impl hLogIdentity_323.2 hCardEqCardSubtypeLe invLeInv aevalCoeff_5 hcardTImpl hValueEqZero_19 hLogLeU hLogEqBy_15 hUt s₂
  have hEInProof_14 := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.hLe_20]) le_rfl
    (by linarith only [hU2Impl, hLogEqLogLeLog_5, hPowIdentity_42, pow_nonneg hEInProof_12 20, pow_nonneg hEInProof_12 40, ht0Impl, hValueNonneg_49])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have h8Impl : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hLogEqBy_100 : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [h8Impl]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) hAddIdentity_267) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left hl2Impl.le hn0Impl, hn0Impl]
  have uniformPoints : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [h8Impl]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left hl2Impl.le hn0Impl, hn0Impl]
  have hcoordEach_2 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hLogBound_42 hValueNonneg_49]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [naturalInProof_40, hq, hValueNonneg_49, mul_le_mul_of_nonneg_left hl2Impl.le hn0Impl]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have hPowEqBy_594 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hMvPolynomialEqZero : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [hMvPolynomialEqZero, hAddIdentity_267]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left hcoordEach_2 (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hEInProof_15) hN1
  have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hLeTransIdentity_12
  have hLamIdentity_4 : (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right hValueNonneg_33 hq0Impl
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ hEInProof_15 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg hT0Impl.le (1 / 10 ^ 5 : ℝ)]
  have hNt : (N * Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact RpowZeroLeSqrtTheory.oneLtValuation coefficientNormInProof (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) hq0Impl) hLamIdentity_4
  have cardInProof_125 : (N * Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans hNt (by linarith only [htT, ht0Impl])
  have hNS : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hPowEqBy_751 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ coefficientNormInProof
    linarith only [hPowNonnegIdentity 160 (by norm_num), htT, ht0Impl, this, hExpBound_10]
  have hPowEqCoefficientNorm_3 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := RpowZeroLeSqrtTheory.powLeN_2 hΘ coefficientNormInProof hN1
  have hAddEqMulNonneg : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) hSqrtEqMulNonneg_3
  have hSqrt_23 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := RpowZeroLeSqrtTheory.sqrtBound_46 hP1 hη.le hSupportMembership_2 hKs hsr hKr hO1
  have hAddEqMulNonneg_6 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hValueNonneg_85) (Real.rpow_nonneg hT0Impl.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr hT0Impl.le))
  have hPowIdentity_611 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    RpowZeroLeSqrtTheory.powLeOne_12 coefficientNormInProof_3 hΘ hPowEqPowLePowRight_13 hValueNonneg_85 hPowEqCoefficientNorm_2
  have sqrtLog_7 := RestrictRestrictContinuousOnInvTheory_2.submoduleSqrt hByIdentity hRingHomIdentity_10 hSt.hValuePos_2 (hSt.step.arithmeticPos.trans_eq (by norm_num)) hAddEqMulNonneg s₃
  have frameInProof_5 : (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [hEInProof_16, hEInProof_15]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [hPowEqPowLePowRight_101]) h3]
    linarith only [hValueNonneg_33, e1, e2]
  have hExpIdentity_25 := RpowZeroLeSqrtTheory.idealEqLog coefficientNormInProof_3 hΘ hps htT hLeTransIdentity_12 hN2 (Nat.cast_nonneg _) frameInProof_5 hn0Impl
    (by linarith only [hMulEqBy_250, hΘ]) hAddEqMulNonneg hSqrt_23 hAddEqMulNonneg_6 hPowIdentity_611 hValueNonneg_49 hLogEqLogLeLog_5
  have hlg := RpowZeroLeSqrtTheory.logIdentity_6 coefficientNormInProof_3 hhT
  have hValueNonneg_53 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hRingHomIdentity_10 (one_le_pow₀ coefficientNormInProof))
  have hEInProof_11 : (N : ℝ) * (2 ^ h₀ * ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have hClosedBallMembership : 0 ≤ 2 ^ h₀ * ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg hLeTransIdentity_24 listHeightLog.le)
    refine RpowZeroLeSqrtTheory.powBoundInProof_784 coefficientNormInProof (Nat.cast_nonneg _) hNS hClosedBallMembership ?_ hValueNonneg_53 hlg
    have hPowEqLeTrans_30 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, ht0Impl]
    calc _ ≤ (2 ^ h₀ * ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg hClosedBallMembership hT0Impl.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk hT0Impl.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowEqLeTrans_30 listHeightLog.le) hT0Impl.le
      _ = h * sc.T ^ 2 := by ring
  have hOneLeSqrt : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le hl1Impl (by linarith only [hn0Impl])
    have := mul_nonneg hAddEqMulNonneg (Real.sqrt_nonneg (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, hAddEqMulNonneg_6]
  have hLogEqBy_203 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, hPowEqInvAnti_3, hLogEqLogLeLog_5, extInProof, hPowIdentity_42, hPowNonnegIdentity 20 (by norm_num), hPowNonnegIdentity 40 (by norm_num), ht0Impl]
  have hLogBound_83 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [hMatrixEqBy_53, hEInProof_16, Nat.cast_nonneg (α := ℝ) matrixInProof_23]
    have hAddEqMulLeMulOfNonnegLeft : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) hLogEqLogLeLog_5 hValueNonneg_49 (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.oneLeMulOfOneLeOfOneLe, hEInProof_7, hAddEqMulLeMulOfNonnegLeft, extInProof, hPowIdentity_42, hLogEqLogLeLog_5, hPowNonnegIdentity 20 (by norm_num), hPowNonnegIdentity 40 (by norm_num),
      hPowNonnegIdentity 2 (by norm_num), ht0Impl]
  have hLogEqBy_228 : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [hU2Impl, hLogEqLogLeLog_5, hPowIdentity_42, pow_nonneg hEInProof_12 20, pow_nonneg hEInProof_12 40, ht0Impl, hValueNonneg_49]
  have subgroupInProof_18 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have hT2Impl : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this hT2Impl
  haveI := cardCardPosIff (r := sc.n) hh1Impl
  haveI : Nonempty (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', hKaehlerDifferentialIdentity_2⟩ := hSubalgebraIdentity_5 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + sc.n * matrixE + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    hByIdentity hef hEInProof_14.1 (fun α => matrixRangeFilter hSt.hValuePos_2 (hSt.step.arithmeticPos.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos hLogEqBy_100 hqz hz1Impl hEInProof_14.2 uniformPoints hPowEqBy_594 invLeInv hLogEqDivLeSelf hNt cardInProof_125 hNS hPowEqBy_751 hPowEqCoefficientNorm_3 hExpIdentity_25 hEInProof_11 hOneLeSqrt hLogEqBy_203 hLogBound_83 hLogEqBy_228
    (by rw [RpowZeroLeSqrtTheory.mulIdentity_472, RpowZeroLeSqrtTheory.mulIdentity_659, hcWImpl]
        exact RpowZeroLeSqrtTheory.powBoundInProof_713 hP1 hLeTransIdentity_12 hM1 hn2 hcomapImpl listHeightLog hD0 hNormEqBy_22 hFinsuppAntidiag hValueNonneg_148 hLLeLam hValueNonneg_53 subgroupInProof_18)
    (RpowZeroLeSqrtTheory.sqrtBound_29 hLeTransIdentity_12 hl1Impl hn2 (by exact_mod_cast hneq) hq0Impl (by linarith only [mul_le_mul_of_nonneg_left hLogEqLogNonneg.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      hAddEqMulNonneg hSqrt_23 hAddEqMulNonneg_6 hPowIdentity_611 hLogBound_42 hnn)
    (RpowZeroLeSqrtTheory.sqrtBound_37 coefficientNormInProof_3 hΘ hPowEqPowLePowRight_13 hLeTransIdentity_12 hONonneg_2)
    (RpowZeroLeSqrtTheory.sqrtBound_30 hK0 hP1 hη.le hSupportMembership_2 hsr hSqrtEqMulNonneg_3 hOr) s₃ sqrtLog_7
  have hSqrtIdentity_22 : o₁ sc ≤ Real.sqrt η := hMemNhdsIdentity.trans hSqrtBoundIdentity_6
  have hPowEqBy_499 : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', artinLSeriesAct ?_ ?_ (hKaehlerDifferentialIdentity_2 _ (hSumIdentity_5 _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ hEInProof_15 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ hEInProof_15 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ hEInProof_15 (by norm_num)
    linarith only [a1, a2, a3, hPowEqBy_499, hLogEqLogLeLog_5, pow_nonneg hEInProof_12 499]
  · rw [pow_succ]
    exact RpowZeroLeSqrtTheory.sqrtBound_43 hK0 hP1 hValueNonneg hη.le hOneBound_22 hSqrtEqMulNonneg_3 hSqrtIdentity_22

end ArtinLSeries.CutOutInWeightImpl.PermCondition
