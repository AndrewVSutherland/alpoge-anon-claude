module
public import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraEqTop
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
import P.ResidueConePoints.PrimewiseSpans.DistLeCard2
import P.ResidueBoxProfiles.RampProfileBounds.UnivGtIdealInclusion
import P.ResidueBoxProfiles.RampProfileBounds.DistMatrix
import P.ResidueBoxProfiles.RampProfileBounds.ExpLeLog
import P.ResidueBoxProfiles.RampProfileBounds.AddIdentity
import P.ResidueBoxProfiles.RampProfileBounds.ToNNRealIdentity
import P.ResidueBoxProfiles.RampProfileBounds.ToNNRealOfApply
import P.ResidueBoxProfiles.RampProfileBounds.DistBound
import P.ResidueBoxProfiles.RampProfileBounds.MeasurableConditionIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ToNNRealCoeHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

open Classical in
theorem detLogIff : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    sc.ω.EvalGtNcardCondition (1 / 8) fun P => ∀ E : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ •
        fibZMod (P : ℕ) (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)))
          (ShiftedCoefficientFamilies.onePointZMod_20 P sc.n onePointZMod_3 (fun i => some (onePointZMod_3 i)) (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))
            (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18) E)
          (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • ShiftedCoefficientFamilies.coreInProof_5 P sc.n (fun φ l => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 (φ, l)).of_applyInProof h η) E (some 0)) ≤
      (C * ResidueFamilyEstimates.oneInProof sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := HPosMeasureTheoryTheory.expLeLog
  obtain ⟨c₁, h₁⟩ := HPosMeasureTheoryTheory.addIdentity_580
  obtain ⟨c₆, h₆⟩ := HPosMeasureTheoryTheory.measurableConditionIdentity_2
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 hN isLtInProof_6 hst hle hoff
  have hMonoIdentity_45 := isLtInProof_6.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := isLtInProof_6.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have hMonoIdentity_34 := isLtInProof_6.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨hgW, hLogIdentity_7, hExpBound_11⟩ := h₆ hN hMonoIdentity_34 hst hle hoff
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.arithmeticInProof_4 (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  obtain ⟨asIdealInProof_4, -, -, -, -, naturalInProof_40, hErrBound⟩ := h₄ hN hMonoIdentity_45 P hP
  obtain ⟨hcard, hptImpl, ℓ, hHcard_8, hℓ⟩ := HPosMeasureTheoryTheory.idealInclusionIdentity_30 P naturalInProof_35
  choose L lamInProof_78 hLbImpl hLc sqrtInProof_42 using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.hOneLeR
  have hη : 0 < η := hN.hValuePos_2
  have hh : 0 < h := hN.h_pos
  have haW : 0 ≤ artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hToNNRealIdentity_10 : ∀ α, (L α).a = Real.toNNReal (artinLSeriesCutOutInWeight_3 h) := fun α => by rw [← lamInProof_78 α, Real.toNNReal_coe]
  have hX : fibZMod (P : ℕ) (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)))
        (ShiftedCoefficientFamilies.onePointZMod_20 P sc.n onePointZMod_3 (fun i => some (onePointZMod_3 i)) (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))
          (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18) E)
        (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1)) =
      fibZMod (P : ℕ) (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)))
        (fun v => boxSum Finset.univ fun b => coneRev (w.sys P naturalInProof_35) sc.n ((L b).a • GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0)) := by
    rw [HPosMeasureTheoryTheory.univGtIdealInclusion P naturalInProof_35 _ _ _ _ hgW hE ℓ hℓ, hptImpl]
    simp only [HPosMeasureTheoryTheory.toNNRealIdentity_18 hr, hToNNRealIdentity_10, hLbImpl, hLc]
  have hF1Impl := HPosMeasureTheoryTheory.distLeCard_27 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement sc.nBound naturalInProof_35 asIdealInProof_4 L hcard ℓ hHcard_8
    (fun b j μ hμ => sqrtInProof_42 b j μ hμ) hE (some 0)
  rw [← hX] at hF1Impl
  simp only [hToNNRealIdentity_10, hLbImpl, hLc, Real.coe_toNNReal _ haW] at hF1Impl
  have hK : (boxSum Finset.univ fun b => coneRev (w.sys P naturalInProof_35) sc.n
        (IndicatorProfiles.indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 b).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun b => IndicatorProfiles.indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 b).of_applyInProof h η)
        (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 b j k) h η)) E (some 0) := by
    unfold ShiftedCoefficientFamilies.coreInProof_5
    rw [dif_pos naturalInProof_35]
  rw [hK] at hF1Impl
  have hmapSpan := HPosMeasureTheoryTheory.distMatrix (w := w) P _ (fun φ l => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 (φ, l)).of_applyInProof h η)
    hLogIdentity_7 hExpBound_11 ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => HPosMeasureTheoryTheory.toNNRealOfApply_3 hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹) •
    ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun b => IndicatorProfiles.indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 b).of_applyInProof h η)
      (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((HPosMeasureTheoryTheory.distBound_54 P _ _ _).trans
    (mul_le_mul_of_nonneg_left hF1Impl (by positivity))) hmapSpan).trans ?_
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by unfold artinLSeriesCutOutInWeight_3; positivity
  have addBound_7 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [addBound_7]
  have hMultisetEqNatDegree : Fintype.card (SubringOrderExponentTestData Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (artinLSeriesCutOutInWeight β r + 1) := by
    simp [SubringOrderExponentTestData, Fintype.card_prod]
  have hMBound_8 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
    rw [hMultisetEqNatDegree]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hM0Impl : (0 : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Nat.cast_nonneg _
  have hMulEqOne_2 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (SubringOrderExponentTestData Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) := Real.sqrt_nonneg _
  have hOneLeSM : 0 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Real.sqrt_nonneg _
  have k1Impl : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤
      ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) *
        Real.sqrt (IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) :=
    mul_le_mul_of_nonneg_right (hMBound_8.trans hMulEqOne_2) hs0
  have k2Impl : ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) *
        Real.sqrt (IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤
      Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) * (ResidueFamilyEstimates.oneInProof sc 1 * (3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hErrBound hOneLeSM]
  have k3 : (3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n)) ≤
      ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [k1Impl, k2Impl]
  have hExpIdentity_20 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
  have subNeZero : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) naturalInProof_35)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hXBound : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
    rw [Real.sqrt_mul hM0Impl, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXBound) hOneLeSM
  have k4 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have k5 := mul_le_mul_of_nonneg_right hExpIdentity_20 hOneLeSM
  nlinarith [k3, k4, k5, hOneLeSM, subNeZero]

end ArtinLSeries.CutOutInWeightImpl.ToNNRealCoeHPosTheory
