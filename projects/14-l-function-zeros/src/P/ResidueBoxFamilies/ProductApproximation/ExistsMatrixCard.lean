module

public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.CardBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogbNonnegRpowLogbTheory

theorem powIdentity_372 {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have hT0Impl : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl, ← Real.rpow_neg hT0Impl]; norm_num

theorem logLeOne_4 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) : (FilterExpCondition.logInProof_3 η : ℝ) * η ≤ 1 := by
  unfold FilterExpCondition.logInProof_3
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem logNonneg_42 {η : ℝ} (hη : 0 < η) : 0 ≤ FilterExpCondition.logInProof_3 η := by
  unfold FilterExpCondition.logInProof_3
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem powLeLogb {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have hT0Impl : 0 < T := by linarith
  have hAlgebraMapNeZero : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one hAlgebraMapNeZero
  have hpowImpl : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hT0Impl]
    norm_cast
  have hJNeR : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [hJNeR, ← hpowImpl]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [hJNeR]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), hpowImpl, Real.rpow_one]; ring

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogbNonnegRpowLogbTheory

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

set_option maxHeartbeats 800000 in
theorem existsMatrixCard_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ}
    {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {D R o ε U : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ carrierInProof_13 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_171 h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_171 h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, toBlocksInProof_2⟩ := cardBound_159
  obtain ⟨hMulNonneg_8, maxInProof_13, hW⟩ := uLeLog hH
  obtain ⟨hSubringConditionPowBound, hF⟩ := powBoundInProof_55 (max maxInProof_13 (max cS 10))
  refine ⟨max hSubringConditionPowBound hMulNonneg_8, max maxInProof_13 (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cW, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max cW cS), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst epInProof_3 hmn extInProof hU2Impl hR0Impl hRBound_2 hD0 isHomogeneousTotalDegree_4 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow
    hValueEqZero_24 hValueNonneg_56 hAddBound_20 s
  have hMonoIdentity_20 := hst.mono hx (le_max_left cF (max cW cS)) le_rfl le_rfl
  have hMonoIdentity_53 := hst.mono hx ((le_max_left cW cS).trans (le_max_right cF (max cW cS)))
    (le_max_left maxInProof_13 (max cS 10)) le_rfl
  obtain ⟨hByIdentity, heC, intermediateFieldInProof_131, hEInProof_19, hLtOfMulLtMulLeft, -, toSInProof, hAInProof_18, hPowIdentity_42, hHFInProof_8⟩ := hF' hx hMonoIdentity_20
  clear hF hF'
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hByIdentity.1
  have hPowEqLeTrans_4 : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) coefficientNormInProof_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowEqLeTrans_4
  clear coefficientNormInProof_3
  have hT0Impl : 0 < sc.T := by linarith
  have hAddNonneg_4 : 10 ≤ max maxInProof_13 (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max maxInProof_13 (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have hPowEqPowLePowRight_38 : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ coefficientNormInProof hAddNonneg_4).trans hHFInProof_8
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hPowEqPowLePowRight_38
  have listHeightLog : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hValueNonneg_21 : 0 < η := hst.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 10000 := hst.step.arithmeticPos
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have ha1Impl : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have ha2Impl : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have hLogEqBy_37 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have hLogIdentity_118 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul listHeightLog.ne' hT0Impl.ne'
  have hLogLeS_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have logInProof_158 : sc.T ≤ sc.Y := intermediateFieldInProof_131.trans (hEInProof_19.trans hLtOfMulLtMulLeft)
  have hLogBound_41 : 1 ≤ Real.log sc.Y := hLogEqBy_37.trans (Real.log_le_log hT0Impl logInProof_158)
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.oneLeMulOfOneLeOfOneLe.trans hst.hLe_14
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left hLogBound_41 hn0Impl]
  have logInProof_166 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.hLe_14
  have hCastNonnegIdentity_40 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have hOneLeLog_2 : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [hLogIdentity_118]; linarith) (by positivity)).trans hAddBound_20
  have hLogIdentity_138 : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have hLogBound_40 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul listHeightLog.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have hLogEqLogNonneg_73 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hh1Impl (one_le_pow₀ coefficientNormInProof))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := hValueEqZero_24.trans hst.hLe_14
  have hn2 : 2 ≤ sc.n := hst.step.hNBound
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hz1Impl : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this hLogIdentity_3.le (by norm_num) (by positivity)]
  obtain ⟨hPowEqPowLePowRight_55, hPowEqPowLePowRight_4, hPowEqRpowLeOneOfOneLeOfNonpos⟩ := LogbNonnegRpowLogbTheory.powIdentity_372 coefficientNormInProof
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have hPowEqInvAnti : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) hAddNonneg_4).trans hPowIdentity_42
  have hLeSelfPowIdentity_15 : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans hPowEqInvAnti
  have hPowEqPowLePowRight_13 : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hPowEqInvAnti
  have hLogIdentity_12 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans hPowEqInvAnti)
  have ht1Impl : (1 : ℝ) ≤ t := le_trans (by norm_num) hLogIdentity_12
  have hPowEqPowLePowRight_137 : t ^ 2 ≤ sc.T := by rw [← hPowEqPowLePowRight_55]; exact pow_le_pow_right₀ ht1Impl (by norm_num)
  have hLeTransIdentity_19 : (100 : ℝ) ≤ t := le_trans (by norm_num) hLogIdentity_12
  have ht0Impl : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right hLeTransIdentity_19 ht0Impl]
  have ht2Impl : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ ht1Impl (by norm_num)
  have hbig : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) hLogIdentity_12 : (10 : ℝ) ^ 6 ≤ t) ht0Impl]
  have heightLogHeight : t ≤ t ^ 100 := le_self_pow₀ ht1Impl (by norm_num)
  have hPowEqBy_447 : 100 * t ^ 100 ≤ sc.T := by
    rw [← hPowEqPowLePowRight_55]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right hLeTransIdentity_19 (pow_nonneg ht0Impl 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ ht1Impl (by norm_num)
  rw [hPowEqPowLePowRight_4] at extInProof hU2Impl
  obtain ⟨hj1, hj2, hj3Impl⟩ := LogbNonnegRpowLogbTheory.powLeLogb coefficientNormInProof
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with hJInvEqPow
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hLogIdentity_3.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have hjle : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left hLogEqBy_37 hCastNonnegIdentity_40, mul_nonneg hCastNonnegIdentity_40 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have hMulIdentity_294 : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have hMulIdentity_514 : 2 * j * h₀ ≤ e := by omega
  have hzcImpl : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have hMulEqMulPos_8 : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right hMulEqMulPos_8 (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have hRpowNonnegIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hMaxIdentity_53 : (5 : ℝ) ≤ Θ ^ (max maxInProof_13 (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hMulEqLeTrans_9 : 5 * ResidueFamilyEstimates.oneInProof sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right hMaxIdentity_53 hRpowNonnegIdentity_2) hAInProof_18
  have hByIdentity_784 : o₁ sc ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hcle : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hValueNonneg_107 : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  have hc0 : 0 ≤ ResidueFamilyEstimates.artinLSeries_4 sc := by unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof; positivity
  have hCardEqBy_111 : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) hFrameIdentity_4.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt hCardEqBy_111
      _ = Θ := Real.sqrt_sq hFrameIdentity_4.le
  have hSqrtEqMulNonneg := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have hSqrtEqBy_43 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq hLogIdentity_138 (by linarith) hFrameIdentity_4.le]
  have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
  have hOneDivPosIdentity_3 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 hT0Impl.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have hinImpl : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) hFrameIdentity_4.le]
    have hLogEqAddNonneg : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul ha2Impl hinImpl hLogEqAddNonneg (by linarith)]
  have hLogEqPowNonneg : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg ht0Impl 100]
  obtain ⟨hSup, hzlImpl⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx hMonoIdentity_53 hmn hLogEqPowNonneg
  have hLogEqBy_89 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max cW cS) : ℕ) := by
      exact_mod_cast (le_max_right cW cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [hLogIdentity_118]; linarith
    have h3 := hst.hLogBound_8
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have hPowEqBy_357 : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg hFrameIdentity_4.le 3), pow_nonneg hFrameIdentity_4.le 3]
  have hPowEqLeTrans : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg hFrameIdentity_4.le 3]
  have hPowEqPowLePowRight_151 : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hPowEqPowLePowRight_13
  have hPowBound_3 : Θ ≤ sc.T := by linarith
  have hLe_56 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_4 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg hT0Impl.le 8)]
  have hPowEqMulLeMulOfNonnegLeft_24 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_38 (by positivity)
  have hScEqLeTrans_2 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have hPowIdentity_450 : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have hLogIdentity_364 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have hsnInProof : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left hLogIdentity_364 (pow_nonneg hT0Impl.le 6)]
  have tendstoFilter_6 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_4 hT0Impl.le]
  have hPowEqPowNonneg_16 : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg hT0Impl.le 8]
  have hidImpl : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← hPowEqPowLePowRight_55]
    field_simp
  have hPowEqLeTrans_26 : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ ht1Impl (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) ht0Impl]
  have hMulIdentity_61 : 6 * Θ ≤ U := by linarith
  have hslImpl := toBlocksInProof_2 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := FilterExpCondition.logInProof_3 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (realInProof_39 := sc.T⁻¹) e j h₀
    hByIdentity (heC.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hCS))) hSup epInProof_3 listHeightLog hValueNonneg_21
    (LogbNonnegRpowLogbTheory.logNonneg_42 hValueNonneg_21) hzcImpl le_rfl hz1Impl
    (by rw [hPowEqPowLePowRight_4]; linarith [mul_le_mul hM hz (by linarith) hFrameIdentity_4.le])
    toSInProof
    (by linarith [mul_le_mul hM hz (by linarith) hFrameIdentity_4.le])
    (by
      have hinImpl : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ hFrameIdentity_4.le]
      have hLogEqAddNonneg : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul ha2Impl (mul_le_mul_of_nonneg_left hinImpl (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right coefficientNormInProof (pow_nonneg hT0Impl.le 7), pow_nonneg hT0Impl.le 7])
    (by linarith [mul_le_mul ha2Impl hRBound_2 hR0Impl (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have hA0Impl : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_151 listHeightLog.le
      have hB2 := mul_le_mul_of_nonneg_left tendstoFilter_6 listHeightLog.le
      have frameInProof_3 : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right hPowBound_3 (pow_nonneg hT0Impl.le 7)]
      linarith [mul_le_mul ha2Impl hA hA0Impl (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [hPowEqPowLePowRight_4]; linarith [pow_nonneg ht0Impl 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    hzlImpl Fintype.card_pos
    (by rw [hPowEqPowLePowRight_4]; linarith)
    (by linarith)
    hj1 hj2 hMulIdentity_514
  obtain ⟨s0, hs0⟩ := hslImpl s
  have coefficientNormMvPolynomial : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hLogEqBy_315 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right coefficientNormMvPolynomial (pow_nonneg hT0Impl.le 7)]
  obtain ⟨s1, hy⟩ := mvPolynomialInProof_2.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left hLogEqBy_315 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg hFrameIdentity_4.le 3)])
    (by
      rw [hPowEqRpowLeOneOfOneLeOfNonpos, hidImpl]
      have realInProof_87 : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right realInProof_87 hONonneg_2
      have h2 := mul_le_mul_of_nonneg_right realInProof_87 hOneDivPosIdentity_3
      have h3 := mul_le_mul_of_nonneg_right hPowEqLeTrans_26 hOneDivPosIdentity_3
      linarith)
    (by
      have hW1Impl := LogbNonnegRpowLogbTheory.logLeOne_4 hValueNonneg_21 (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have hLogEqBy_42 : (m : ℝ) * (((FilterExpCondition.logInProof_3 η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left hW1Impl hm0]
      have hNNRealEqBy : Real.sqrt (m * (((FilterExpCondition.logInProof_3 η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLogEqBy_42 (by positivity))
      have hErrBound : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right ha1Impl hValueNonneg_107,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact artinLSeriesAct
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 hRpowNonnegIdentity_2,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + ResidueFamilyEstimates.oneInProof sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
