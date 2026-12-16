module
public import P.ResidueBoxFamilies.ProductApproximation.ZilberPinkHeightsEqToL
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixQ
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard
public import P.ResidueBoxProfiles.RampProfileBounds.LtSuccIffIsLt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.AddBound
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LogLePow
public import P.ResidueBoxProfiles.RampProfileBounds.MulIdentityLeSqrt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open Classical

namespace NeZeroMeasureTheoryTheory

theorem unfoldMatrix_6 {P : MatrixInProof} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) : P.SubringLamCondition m k₀ (logInProof_13 η) := by
  unfold MatrixInProof.SubringLamCondition at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k hNeInProof => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k hNeInProof
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold FilterExpCondition.logInProof_3 logInProof_13
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end NeZeroMeasureTheoryTheory

set_option maxHeartbeats 800000 in
theorem expLeLog_3 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {finiteIndexInProof_18 : Φ × Fin (sc.n + 1) → MatrixInProof} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν matrixE U δ δ₁ : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    PowBoundAddBoundLamSqLeData h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ carrierInProof_13 →
    RampProfiles.NeZeroMatrixToNNRealData w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) finiteIndexInProof_18 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * matrixE → matrixE ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ carrierInProof_13 → eq₁ ≤ eq → e'' + 3 * artinLSeriesCutOutInWeight (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : mvPolynomialInProof_2 w sc h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((artinLSeriesCutOutInWeight (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) * artinLSeriesCutOutInWeight_2 (1 / 20) sc.n * (matrixE + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨hScIdentity_24, hEInProof_20, C₁, hC₁, hrc⟩ := expLeLog_2 hH
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := ArtinLSeries.CutOutInWeightImpl.existsMatrixQ
  obtain ⟨hPowBound_159, hsfImpl⟩ := powBoundInProof_55 (hEInProof_20 + isAdicCompleteIdeal_2 + 8)
  obtain ⟨hArtinLSeriesLog, hsup⟩ := ArtinLSeries.BoxShearEstimates.logInProof_10 hH
  refine ⟨max hScIdentity_24 (max hPowBound_159 hArtinLSeriesLog), hEInProof_20 + isAdicCompleteIdeal_2 + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, hMonoIdentity_12⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := hsfImpl ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, hLeTransIdentity_33⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc hsfImpl hsup
  refine ⟨2 * (c₁ + c₂ + cS + isAdicCompleteIdeal_2 + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η Φ _ _ _ finiteIndexInProof_18 k₀ eq eq₁ e'' D R o ν matrixE U δ δ₁ hx hS hN hX hCutEqMin extInProof hU2Impl hR0Impl hRBound_2 hD0
    isHomogeneousTotalDegree_4 hONonneg_2 hOLePow hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 realInProof_32 hPowLeMul_3 hMulBound_42 heq hEqBound_3 he'' hExpBoundIdentity
  set c₀ : ℕ := c₁ + c₂ + cS + isAdicCompleteIdeal_2 + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨hByIdentity, he, intermediateFieldInProof_131, hEInProof_19, hLtOfMulLtMulLeft, -, hCardLeR, hEInProof_30, hPowBound_3, hSwapIdentity⟩ :=
    hsf' hx (MetricSpaceCountablePolynomialDep.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hByIdentity.1
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogBound_37 : (5000 : ℝ) ≤ Real.log sc.T := OneSubInvLeLogOfPosLeSqrtTheory.logBound_294 hByIdentity.1
  have hLogEqLogNonneg_5 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) hLogBound_37
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have cardInProof_129 : (100 : ℝ) ≤ carrierInProof_13 := hS.hLe_20
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hn2 : 2 ≤ sc.n := hS.step.hNBound
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hLtOfLtOfLeIdentity (intermediateFieldInProof_131.trans (hEInProof_19.trans hLtOfMulLtMulLeft))
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (hLogBound_37.trans hY)
  have hNBound_8 : (sc.n : ℝ) * 5000 ≤ carrierInProof_13 :=
    (mul_le_mul_of_nonneg_left (hLogBound_37.trans hY) hn0Impl).trans hS.oneLeMulOfOneLeOfOneLe
  have hLeTransIdentity_182 : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right hn0Impl (by norm_num)) (hNBound_8.trans hEInProof_7)
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSwapIdentity
  have hLtOfLtOfLeIdentity_3 : (0 : ℝ) < h := lt_of_lt_of_le one_pos hh1Impl
  have hhT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hLtOfLtOfLeIdentity intermediateFieldInProof_131
  have hLogIdentity_138 : Real.log sc.T ≤ Θ := hhT.trans (hS.hT.trans hEInProof_7)
  have hcTImpl : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hLogEqLogNonneg_5).trans
      ((mul_le_mul_of_nonneg_left hhT (Nat.cast_nonneg _)).trans hS.hLogBound_8)
  have hMaxIdentity : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    OneSubInvLeLogOfPosLeSqrtTheory.powBoundInProof_127 hLtOfLtOfLeIdentity hLogEqLogNonneg_5 (hcTImpl (2 * a) ha) hN'
  have hAddEqAddBound_4 : (artinLSeriesCutOutInWeight (1 / 20) sc.n : ℝ) + 1 ≤ carrierInProof_13 := OneSubInvLeLogOfPosLeSqrtTheory.addBound_341 hNBound_8 cardInProof_129
  have hLeTransIdentity_8 : (artinLSeriesCutOutInWeight (1 / 20) sc.n : ℝ) ≤ carrierInProof_13 := le_trans (le_add_of_nonneg_right zero_le_one) hAddEqAddBound_4
  have hStepIdentity_2 := OneSubInvLeLogOfPosLeSqrtTheory.cardLePow_60 hS.step.names (hAddEqAddBound_4.trans hEInProof_7)
  have memComplSingletonIff : 1 / (1 / 20 : ℝ) ≤ carrierInProof_13 := le_trans (by norm_num) cardInProof_129
  have hPowEqMulNonneg : Θ ≤ Θ ^ 2 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have hTBound_3 : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4
  have hPowIdentity_589 : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ hOneStrictBound_2 ha).trans hS.step.pow_le
  have hPowEqPowLePowRight_17 : Θ ^ 2 ≤ sc.T := hPowIdentity_589 2 (by omega)
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hPowLeT_4 : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans (hPowBound_3.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hPowIdentity_43 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have hPowEqLeTrans_80 : 100 * Θ ≤ Θ ^ 8 := hTBound_3.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) hPowIdentity_43)
  have hPowIdentity_42 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := hPowEqLeTrans_80.trans hPowLeT_4
  have hPowEqLeTrans_77 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right hPowLeT_4 (by norm_num)) extInProof
  have hS2 : MetricSpaceCountablePolynomialDep ce c₁ hEInProof_20 B x carrierInProof_13 (Θ ^ 2) sc h η (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n)) := by
    have h2 : MetricSpaceCountablePolynomialDep ce (c₀ * 2) (hEInProof_20 + isAdicCompleteIdeal_2 + 8) B x carrierInProof_13 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact MetricSpaceCountablePolynomialDep.mono hx (by omega) (by omega) le_rfl (MetricSpaceCountablePolynomialDep.pow hx (by norm_num) hStepIdentity_2 h2)
  obtain ⟨u, -⟩ := hMonoIdentity_12 (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN hLeTransIdentity_8 memComplSingletonIff hX hCutEqMin
    (le_trans (div_le_div_of_nonneg_left ht0Impl (by norm_num) (by norm_num)) extInProof) hU2Impl hR0Impl (hRBound_2.trans hPowEqMulNonneg) hD0
    (isHomogeneousTotalDegree_4.trans (mul_le_mul_of_nonneg_left hPowEqMulNonneg hLtOfLtOfLeIdentity_3.le)) hONonneg_2
    (hOLePow.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))) le_rfl heq hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 realInProof_32 hPowLeMul_3
    (hMulBound_42.trans hPowEqMulNonneg) (by omega) (by omega) (by omega)
    (hExpBoundIdentity.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear hMonoIdentity_12
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.hValueNonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.hValuePos_2.le⟩))
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hExistsPrimeLtAndLeTwoMulExp_2, hExistsPrimeLtAndLeTwoMulExp_3⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨hCardIdentity_90, hEInProof_26⟩ := OneSubInvLeLogOfPosLeSqrtTheory.mulStrictBound_10 hX1 hExistsPrimeLtAndLeTwoMulExp_2 hExistsPrimeLtAndLeTwoMulExp_3
  clear hExistsPrimeLtAndLeTwoMulExp_2 hExistsPrimeLtAndLeTwoMulExp_3
  have hNormLeT : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans hEInProof_7
  have hMulEqLeTrans_21 : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hFrameIdentity_4) hTBound_3) hPowEqPowLePowRight_17
  have hMulLeMulOfNonnegLeftIdentity_3 : (q₀ : ℝ) ≤ sc.T := hEInProof_26.trans ((mul_le_mul_of_nonneg_left hNormLeT (by norm_num)).trans hMulEqLeTrans_21)
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans (by linarith) hMulEqLeTrans_21
  have hLogIdentity_152 := hLeTransIdentity_33 (2 * c₀) (by omega) B x w sc h η sc.n k₀ (logInProof_13 η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.isDedekindDomainNeIsIntegral hByIdentity hN.hValuePos_2 (le_trans hS.step.arithmeticPos (by norm_num))
    (hN.hValueNonpos.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.hValuePos_2.le))) hExistsPrimeLtAndLeTwoMulExp hMulLeMulOfNonnegLeftIdentity_3
    (OneSubInvLeLogOfPosLeSqrtTheory.expLeMul_5 hN.hValuePos_2 hS.step.arithmeticPos hCardIdentity_90 hExpBound_10)
    (hNormLeT.trans (hPowEqMulNonneg.trans hPowEqPowLePowRight_17))
    (OneSubInvLeLogOfPosLeSqrtTheory.expBound_107 hLtOfLtOfLeIdentity_3 hS.isDedekindDomainNeIsIntegral.hMulBound_3 (hNormLeT.trans (hPowEqMulNonneg.trans hPowEqPowLePowRight_17)))
    ((OneSubInvLeLogOfPosLeSqrtTheory.expBound_88 hN.hValuePos_2 hS.step.arithmeticPos).trans (le_trans (by norm_num) hExpBound_10))
    (OneSubInvLeLogOfPosLeSqrtTheory.logLeT_4 hN.hValuePos_2 hS.step.eta hN.hValueNonpos hNormLeT (le_trans (by norm_num) hΘ) (hPowIdentity_589 3 (by omega)))
    le_rfl
    (OneSubInvLeLogOfPosLeSqrtTheory.naturalBound (hcTImpl cS (by omega)) (by exact_mod_cast hn2) hHahnSeriesIdentity)
    (OneSubInvLeLogOfPosLeSqrtTheory.logBound_282 hU2Impl htT (le_trans (by linarith) hPowIdentity_42) (hLogIdentity_138.trans (le_trans (by linarith) hPowIdentity_42)) hFrameIdentity_4)
  have logInProof_150 : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [OneSubInvLeLogOfPosLeSqrtTheory.logIdentity_30]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans hEInProof_7)
  have hLogEqBy_11 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.oneLeMulOfOneLeOfOneLe.trans hEInProof_7) (by norm_num)
  obtain ⟨SubgroupSubgroupOfCarrier, hAevalGtElim, hQq, hPosOfNeZeroIdentity, mvPowerSeriesPderiv_2⟩ := OneSubInvLeLogOfPosLeSqrtTheory.logPos_27
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ coefficientNormInProof))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := OneSubInvLeLogOfPosLeSqrtTheory.aLePow_14 (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) hPowEqLeTrans_77 hPowIdentity_43 hTBound_3
      linarith)
    (by
      have := OneSubInvLeLogOfPosLeSqrtTheory.aLePow_14 (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) hPowEqLeTrans_77 hPowIdentity_43 hTBound_3
      linarith)
  have : NeZero SubgroupSubgroupOfCarrier := ⟨hAevalGtElim.ne'⟩
  obtain ⟨hs1, hSBound_4, hSideEqMulNonneg_2⟩ := OneSubInvLeLogOfPosLeSqrtTheory.finrankBound_10 (W := Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) hStepIdentity_2
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans hEInProof_7)) hΘ
  have hOneLeExp : ((cexpInProof_2 (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (cexpBound hN).1)]; exact (cexpBound hN).2
  have hValuePos_26 : (0 : ℝ) ≤ ((cexpInProof_2 (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := OneSubInvLeLogOfPosLeSqrtTheory.sqrtBound_4 hValuePos_26 hOneLeExp hs1 hSBound_4 coefficientNormInProof hLogIdentity_138 hΘ
  have hSqrtEqMulNonneg_4 : Θ ^ 13 ≤ sc.T := hPowIdentity_589 13 (by omega)
  have hSubmoduleNonneg_3 : (0 : ℝ) ≤ ∑ l, (artinLSeriesCutOutInWeight_4 (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hWt : ∑ l, (artinLSeriesCutOutInWeight_4 (1 / 20) sc.n l : ℝ) ≤ (artinLSeriesCutOutInWeight (1 / 20) sc.n : ℝ) + 1 := sumLeAdd hN
  have hρ : (artinLSeriesCutOutInWeight_2 (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold artinLSeriesCutOutInWeight_2; push_cast
    have : (2 : ℝ) * sc.n ≤ carrierInProof_13 := le_trans (mul_le_mul_of_nonneg_right (by norm_num) hn0Impl |>.trans_eq (mul_comm _ _))
      hNBound_8
    linarith
  have hE0 : 0 ≤ matrixE := OneSubInvLeLogOfPosLeSqrtTheory.eNonneg_4 (by exact_mod_cast Fintype.card_pos) hPowLeMul_3
  have hPowEqPowLePowRight_74 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hSwapIdentity
  have hLogIdentity_3 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) hLtOfLtOfLeIdentity.ne']
    have := hS.hT
    linarith
  have hAddLeFoldl := InvRpowSqrtLeOneTheory.submoduleLePow_16 (K := ⌈C₁⌉₊) hSubmoduleNonneg_3 (hWt.trans (hAddEqAddBound_4.trans hEInProof_7)) hD0 isHomogeneousTotalDegree_4
    (le_trans (by norm_num) hC₁) (OneSubInvLeLogOfPosLeSqrtTheory.cLePow_3 (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) hStepIdentity_2
    (Nat.cast_nonneg _) hρ hE0 hMulBound_42 hΘ (hPowIdentity_589 _ (by omega)) hPowEqPowLePowRight_74 hLogIdentity_3
  have subgroupInProof_18 : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, hAlgebraMapIffValuation⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := logInProof_13 η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => SubgroupSubgroupOfCarrier) (K := matrixInProof_144 (β := 1 / 20) h η finiteIndexInProof_18) (P' := matrixInProof_145 (β := 1 / 20) h η k₀)
    (P := matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (mulIdentity := Real.sqrt sc.n)
    (s := (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (cexpInProof_2 (1 / 20) sc.n).toNNReal u.u hByIdentity (OneSubInvLeLogOfPosLeSqrtTheory.addLeLog he (by omega) coefficientNormInProof) hLogIdentity_152
    (fun α => NeZeroMeasureTheoryTheory.unfoldMatrix_6 hN.hValuePos_2 hN.hValueNonpos
      (ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.logUnfoldMatrix hN (fun β => logInProof_90 hN hCutEqMin β) α))
    (fun α => ltSuccIffIsLt_3 hN.h_pos hN.hValuePos_2 hN.hValuePos hN.hLe_12 hN.hOneLeR hN.hValueNonpos α)
    (fun α => NeZeroMeasureTheoryTheory.unfoldMatrix_6 hN.hValuePos_2 hN.hValueNonpos (logHPos hN α)) hOneLeExp
    (fun α j k => cexpToNNReal_2 hN hCutEqMin α j k) (fun α j k => cexpToNNReal hN α j k)
    (hStepIdentity_2.trans ((pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hPowLeT_4))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (OneSubInvLeLogOfPosLeSqrtTheory.sqrtLeT (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (hLeTransIdentity_182.trans (le_trans (le_mul_of_one_le_left hFrameIdentity_4 (by norm_num)) hPowIdentity_42)))
    (fun α => (ArtinLSeries.RampProfiles.CeilToNatSelfLeToNatTheory.rangeIoiLeM hN.h_pos hN.hValuePos_2 (le_trans hS.step.arithmeticPos (by norm_num))
      le_rfl (logHPos hN α)).trans (Real.sq_sqrt hn0Impl).ge)
    (OneSubInvLeLogOfPosLeSqrtTheory.logLeT_5 hU2Impl hLogIdentity_138 (le_trans (by linarith) hPowIdentity_42) hFrameIdentity_4)
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.aLePow_14 (by linarith) hPowEqLeTrans_77 hPowIdentity_43 hTBound_3)
    (OneSubInvLeLogOfPosLeSqrtTheory.addLeMul_4 (Real.log_le_log (by exact_mod_cast hExistsPrimeLtAndLeTwoMulExp.pos) (hMulLeMulOfNonnegLeftIdentity_3.trans (intermediateFieldInProof_131.trans (hEInProof_19.trans hLtOfMulLtMulLeft))))
      (hcTImpl cS (by omega)) hHahnSeriesIdentity)
    (by
      have hb : ((isAdicCompleteIdeal_2 : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := hcTImpl (isAdicCompleteIdeal_2 + 60) (by omega)
        push_cast at this
        linarith
      exact OneSubInvLeLogOfPosLeSqrtTheory.logBoundLePow hLogEqBy_11 hb hPowEqLeTrans_77 hPowIdentity_43 hTBound_3)
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.powBoundInProof_166 (hMaxIdentity 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.powBoundInProof_166 (hMaxIdentity 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.powBoundInProof_166 (hMaxIdentity isAdicCompleteIdeal_2 sc.n (by omega) le_rfl) (by omega))
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.logBound_317 hExistsPrimeLtAndLeTwoMulExp.pos hEInProof_26 (hcTImpl cS (by omega)) hExpBoundIdentity (by omega))
    (fun _ => OneSubInvLeLogOfPosLeSqrtTheory.logBound_317 hExistsPrimeLtAndLeTwoMulExp.pos hEInProof_26 (hcTImpl cS (by omega)) hExpBoundIdentity le_rfl)
    (fun _ => hQq) (fun _ => ⟨hPosOfNeZeroIdentity, mvPowerSeriesPderiv_2⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : SubringOrderExponentTestData Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          OneSubInvLeLogOfPosLeSqrtTheory.logIdentity_30]
        exact hSideEqMulNonneg_2
      have hPowEqPowMul_14 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact hPowIdentity_589 12 (by omega)
      have hCoefficientNormIdentity_4 := OneSubInvLeLogOfPosLeSqrtTheory.logLePow_52 hValuePos_26 hOneLeExp hs1 hSBound_4 coefficientNormInProof hLogIdentity_138 hΘ
      have logHeightLeNum := rationalPointUnivCard hCardLeR (cexpInProof_2 (1 / 20) sc.n).toNNReal (hOneLeExp.trans coefficientNormInProof) hs1 (hSBound_4.trans (hPowIdentity_589 4 (by omega)))
        hcard hPowEqPowMul_14 (hCoefficientNormIdentity_4.trans hSqrtEqMulNonneg_4) ((le_add_of_nonneg_right subgroupInProof_18).trans hAddLeFoldl) u.rat
      refine (addBound_442 logHeightLeNum X hX').trans ?_
      have hPrimrecSuccIdentity : o ≤ 1 := hOLePow.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
      have hPowEqRpowLeOneOfOneLeOfNonpos : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
      exact OneSubInvLeLogOfPosLeSqrtTheory.logLePow_56 le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left hPrimrecSuccIdentity (by positivity)).trans_eq (mul_one _)) hPowEqRpowLeOneOfOneLeOfNonpos)
        hValuePos_26 hOneLeExp hs1 hSBound_4 coefficientNormInProof hLogIdentity_138 hΘ (hPowIdentity_589 28 (by omega)))
    u.upper u.mod hCardLeR hs1 (hSBound_4.trans (hPowIdentity_589 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, OneSubInvLeLogOfPosLeSqrtTheory.logIdentity_30]
      linarith)
    (by linarith)
    (by linarith)
  have hsq1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.arithmeticPos (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (hEInProof_20 + isAdicCompleteIdeal_2 + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ hOneStrictBound_2 (by omega))
  obtain ⟨hSqrtBoundCoefficientNorm_2, hPowEqBy_5, hSqrtBoundCoefficientNorm, hSEqMulRightCancel⟩ := InvRpowSqrtLeOneTheory.sqrtBound_6 coefficientNormInProof hN.hValuePos_2 (le_trans hS.step.arithmeticPos (by norm_num)) hP hEInProof_30
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have ht1Impl : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hLeTransIdentity_27 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) hPowIdentity_42
  have hPowEqLeTrans_30 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ ht1Impl (by norm_num)) htT
  have hκ := InvRpowSqrtLeOneTheory.powLeS0 (M := (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    coefficientNormInProof (by positivity) (hStepIdentity_2.trans hPowEqPowLePowRight_17) ht0Impl hPowEqLeTrans_30 (by positivity) hSEqMulRightCancel
  have hG0Impl : (0 : ℝ) ≤ ∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold rangeIoi
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : SubringOrderExponentTestData Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (ArtinLSeries.RampProfiles.CeilToNatSelfLeToNatTheory.rangeIoiLeM hN.h_pos hN.hValuePos_2 (le_trans hS.step.arithmeticPos (by norm_num))
            le_rfl (logHPos hN α)).trans (Real.sq_sqrt hn0Impl).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSqrtEqOneLeSqrt : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have hSqrtEqLeRfl : Real.sqrt sc.n ≤ sc.n := OneSubInvLeLogOfPosLeSqrtTheory.sqrtLeT (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have hBijectiveKerEqSpanEq : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 4 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hce : (0 : ℝ) ≤ ResidueFamilyEstimates.artinLSeries_4 sc := by unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof; positivity
  have hValueNonneg_22 : (0 : ℝ) ≤ toFunToLex ((Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold toFunToLex; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (sqrtMulIdentity sc (∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (ofApply h η (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * ResidueFamilyEstimates.oneInProof sc 4) (8 * δ₁ + Real.sqrt η + 4 * ResidueFamilyEstimates.oneInProof sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) sc.n) : ℝ)]
    unfold sqrtMulIdentity
    refine (InvRpowSqrtLeOneTheory.sqrtLeMulIdentity hM1 hG0Impl hG hSqrtEqOneLeSqrt (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (InvRpowSqrtLeOneTheory.mulIdentityLeSqrt (Real.sqrt_nonneg _) hSqrtEqLeRfl hValueNonneg hValueNonneg_65 hN.hValuePos_2.le
      hSqrtBoundCoefficientNorm_2 hPowEqBy_5 hSqrtBoundCoefficientNorm hκ) (by linarith)
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ artinLSeriesCutOutInWeight_2 (1 / 20) sc.n by unfold artinLSeriesCutOutInWeight_2; omega)
  obtain ⟨st', hst'⟩ := mvPolynomialInProof_2.mono
    (InvRpowSqrtLeOneTheory.submoduleLeAdd_9 hWt hD0 (le_trans (by norm_num) hC₁) hM1 algebraMapInProof_148 hE0 hΘ hPowEqPowLePowRight_17 hPowEqPowLePowRight_74 hLogIdentity_3)
    (hrange.trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num : 13 ≤ 40)))
    (InvRpowSqrtLeOneTheory.powBoundInProof_931 hOneLeExp coefficientNormInProof hLeTransIdentity_27) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact artinLSeriesAct (InvRpowSqrtLeOneTheory.powBoundInProof_729 hLogIdentity_138 hΘ) (by linarith) hAlgebraMapIffValuation

end ArtinLSeries.CutOutInWeightImpl.PermCondition

end
