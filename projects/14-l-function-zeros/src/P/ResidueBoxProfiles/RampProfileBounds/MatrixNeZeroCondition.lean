module
public import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraEqTop
public import P.ResidueBoxProfiles.RampProfileBounds.DetLogIff
public import P.ResidueBoxProfiles.RampProfileBounds.TopBound
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def MatrixNeZeroCondition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    (∀ α j k, RampProfiles.ExpCondition_12 η β k → finiteIndexInProof_18 α j k = RampProfiles.subringIdentity r α.2 j k) →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → envInProof ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AtTopMeasureCondition sc Q ((finiteIndexInProof_18 α).of_applyInProof h η),
      ∀ J' : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q' ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η),
        CondSuccCondition (famBox_3 h Q' R₀ (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
          (FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl) ((C * ResidueFamilyEstimates.oneInProof sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) + C * ResidueFamilyEstimates.oneInProof sc 7 + C / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))

namespace HPosYTheory

theorem valuationStrictBound_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem famSmul_9 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e : ℝ}
    (h : CondSuccCondition y (FamImpl.smul 1 y') e) : CondSuccCondition y y' e := fun X hX => by
  have h1 : (FamImpl.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem ltOfLtOfLeHmarkedLe {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hscImpl.1
  have hmarkedImpl : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ hscImpl.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold ResidueFamilyEstimates.oneInProof
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) hmarkedImpl

set_option maxHeartbeats 800000 in
theorem existsMatrixNeZero_8 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    (∀ α j k, RampProfiles.ExpCondition_12 η β k → finiteIndexInProof_18 α j k = RampProfiles.subringIdentity r α.2 j k) →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → envInProof ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AtTopMeasureCondition sc Q ((finiteIndexInProof_18 α).of_applyInProof h η),
      ∀ J' : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q' ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η),
        CondSuccCondition (famBox_3 h Q' R₀ (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
          (FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl) ((C * ResidueFamilyEstimates.oneInProof sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) +
            C * ResidueFamilyEstimates.oneInProof sc 7 + C / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := SqrtMulEnvTheory.logLeAdd_20
  obtain ⟨cBImpl, CardBoxCondition, hB⟩ := ToNNRealCoeHPosTheory.detLogIff
  obtain ⟨cS, hS⟩ := HPosRpowNegOneTheory.topBound_3
  refine ⟨max isAdicCompleteIdeal_2 (max cBImpl cS), max CardBoxCondition 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 Q Q' _ _ R₀ hN hR hst hle hAddBound_23 envInProof_8 hAddBound_19 envInProof_4 hLogEqLeTrans_3 mvPowerSeriesPderiv_2
    hq₀ hLogEqBy_142 hR₀ envInProof_2 J J'
  have hRA := hR.mono (le_max_left isAdicCompleteIdeal_2 (max cBImpl cS))
  have hAlgebraMapMemO := hR.mono ((le_max_left cBImpl cS).trans (le_max_right isAdicCompleteIdeal_2 (max cBImpl cS)))
  have hRS := hR.mono ((le_max_right cBImpl cS).trans (le_max_right isAdicCompleteIdeal_2 (max cBImpl cS)))
  obtain ⟨realInProof_81, tendstoFilter_6, realInProof_49, hPowEqPowLePowRight, hcTImpl, hSqrtIdentity_7, h2t, hExpIdentity_6⟩ := hS hN hRS.env hRS.realInProof_8 hRS.hLe_21
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hA hN hRA hst hle hAddBound_23 hLogEqLeTrans_3 mvPowerSeriesPderiv_2 J
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hscImpl.1
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := mvPowerSeriesPderiv_2.trans hR.hUSLePow
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hPolynomialIdentity_5 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have hByIdentity_487 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ hAddBound_19
    have h4 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have hr1 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hExpBound_10 zero_le_one (by linarith)
      linarith
    nlinarith
  have hLogIdentity_3 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log hPolynomialIdentity_5 hByIdentity_487
    linarith
  have hnm : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hCardLePow
  have ht0Impl : 0 < Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := NNReal.coe_pos.mp (hT0Impl.trans_le tendstoFilter_6)
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := Nat.cast_pos.mpr (by have := hN.hOneLeR; unfold artinLSeriesCutOutInWeight_2; omega)
  have hMulEqMulNonneg_3 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := mul_nonneg (by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]) kInProof.le
  have hptImpl : GcdCondition onePointZMod_3 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [onePointZMod_3]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (onePointZMod_3 i) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [onePointZMod_3] <;> norm_num
  have hValueNeZero_21 : ∀ i : Fin 3, CondSuccCondition (setoidInProof (β := β) (some (onePointZMod_3 i)) Q'
      (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q') (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
        (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)))
      ((((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 *
        Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))) :=
    fun i => FamilyOperations.CondSuccCondition.smul _ (ShiftedCoefficientFamilies.evalIdentity_33 (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (q' := fun _ => Q')
      (some (onePointZMod_3 i)) (2 * r : ℝ≥0) hMatrixConditionGt)
  have hInjBound := FamilyOperations.CondSuccCondition.aevalEqAlgebraMap injectiveInProof_13 hptImpl (by norm_num : 0 < 3) ht0Impl R₀ hValueNeZero_21
  have hPowBound_80 : ∀ (_ : Fin 3) (_ : SubringOrderExponentTestData Φ β r),
      (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ hAddBound_19
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [ltTransPolynomialIdentityLt, hp]
  have hValuationEqBy : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr ht0Impl), Real.coe_toNNReal _ hMulEqMulNonneg_3]
    linarith
  have fullCondition := ShiftedCoefficientFamilies.famGt_6 (k := 3) hscImpl injectiveInProof_13 le_rfl (by push_cast; linarith) hptImpl
        ⟨fun i => by fin_cases i <;> simp [onePointZMod_3] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) tendstoFilter_6 realInProof_49 R₀ envInProof_2 hPowEqPowLePowRight (fun i => some (onePointZMod_3 i)) hnd
    (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => hcTImpl) (g := fun _ => SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18)
    (fun _ x => (labOfApply x).of_applyInProof) (fun _ x => (labOfApply x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => hLogLePow_12)
    (fun _ => labOfApply) Q' hPowBound_80 hq₀ (o := ResidueFamilyEstimates.oneInProof sc 5) (ltOfLtOfLeHmarkedLe hscImpl)
    (fun i => MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl (some (onePointZMod_3 i)) (hnd i) (2 * r : ℝ≥0)
      ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) hcTImpl labOfApply (fun _ => hq₀) (fun _ => hLogIdentity_3) hnm) hValuationEqBy)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η)
    (fun x => (J' x).of_applyInProof) (fun x => (J' x).le_one) J' _ (hB hN hAlgebraMapMemO hst hle hAddBound_23)
  have hfin := valuationStrictBound_3 hInjBound (famSmul_9 fullCondition)
  intro X hX
  refine (hfin X hX).trans ?_
  have hMinLeLeftIdentity : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (artinLSeriesCutOutInWeight_2 β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ kInProof.ne'
  have hM0Impl : (0 : ℝ) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  have hCB : CardBoxCondition ≤ max CardBoxCondition 0 := le_max_left _ _
  have hMaxEqLeMaxRight_8 : 0 ≤ max CardBoxCondition 0 := le_max_right _ _
  have a0 : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 *
      Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) = ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, hMinLeLeftIdentity, one_mul]
  have a1 := mul_le_mul_of_nonneg_right hSqrtIdentity_7 hM0Impl
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg hExpIdentity_6 hM0Impl)
  have a4Impl := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs hM0Impl)
  have ackBound_2 := mul_nonneg hs hM0Impl
  have ackBound_3 := mul_nonneg hMaxEqLeMaxRight_8 (mul_nonneg hExpIdentity_6 hM0Impl)
  have a7 : 0 ≤ (max CardBoxCondition 0 + 100) / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := div_nonneg (by linarith) hMulEqMulNonneg_3
  have a2 := mul_nonneg hExpIdentity_6 hM0Impl
  have hMulNonnegIdentity_13 := mul_nonneg hMaxEqLeMaxRight_8 (mul_nonneg hs hM0Impl)
  have hRpowLeRpowOfExponentLeIdentity_5 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have ackBound_5 := mul_nonneg hMaxEqLeMaxRight_8 (hExpIdentity_6.trans hRpowLeRpowOfExponentLeIdentity_5)
  rw [a0]
  linarith [a1, a2, a3, a4Impl, ackBound_2, ackBound_3, hMulNonnegIdentity_13, a7, ackBound_5, h2t, hRpowLeRpowOfExponentLeIdentity_5, hExpIdentity_6]

end HPosYTheory

theorem maxCoefficientNorm : MatrixNeZeroCondition := by
  obtain ⟨c, C, hC⟩ := HPosYTheory.existsMatrixNeZero_8
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 Q Q' _ _ R₀ hN hR hst hle hAddBound_23 hIcoInclusion hAddBound_19 hLogLePow_16 hLogEqLeTrans_3 mvPowerSeriesPderiv_2
    hq₀ hLogEqBy_142 hR₀ envInProof_2 J J' X hX
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.subfieldIdentity_2.1
  have hRpowLeRpowOfExponentLeIdentity_5 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith) _
  have hMulEqMulNonneg_3 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := mul_nonneg (by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle hAddBound_23 hIcoInclusion hAddBound_19 ((Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (le_max_left _ _)).trans hLogLePow_16) hLogEqLeTrans_3 mvPowerSeriesPderiv_2 hq₀ hLogEqBy_142 hR₀ envInProof_2 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hAddNonneg_3 : 0 ≤ max C 0 := le_max_right _ _
  have b1Impl : C * ResidueFamilyEstimates.oneInProof sc 5 ≤ max C 0 * ResidueFamilyEstimates.oneInProof sc 7 :=
    (mul_le_mul_of_nonneg_right hCm hExpIdentity_6).trans (mul_le_mul_of_nonneg_left hRpowLeRpowOfExponentLeIdentity_5 hAddNonneg_3)
  have b2Impl : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hCm hs
  have b3Impl : C / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) ≤ max C 0 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := div_le_div_of_nonneg_right hCm hMulEqMulNonneg_3
  have b4Impl : 0 ≤ max C 0 * ResidueFamilyEstimates.oneInProof sc 7 := mul_nonneg hAddNonneg_3 (hExpIdentity_6.trans hRpowLeRpowOfExponentLeIdentity_5)
  have pointSubmoduleLePow := mul_le_mul_of_nonneg_right (add_le_add b1Impl b2Impl) hM
  have phiInProof : C * ResidueFamilyEstimates.oneInProof sc 7 ≤ max C 0 * ResidueFamilyEstimates.oneInProof sc 7 := mul_le_mul_of_nonneg_right hCm (hExpIdentity_6.trans hRpowLeRpowOfExponentLeIdentity_5)
  linarith

end ArtinLSeries.CutOutInWeightImpl
