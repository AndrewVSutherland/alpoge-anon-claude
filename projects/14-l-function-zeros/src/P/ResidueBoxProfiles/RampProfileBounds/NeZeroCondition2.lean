module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroCondition4
public import P.ResidueBoxFamilies.UniformVariables.NeZeroMatrixCondition
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RampProfileBounds.CardFintCondition
public import P.ResidueBoxProfiles.RampProfileBounds.LtSuccIffIsLt
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosCardEqZeroIffTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroCondition_5 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q Q₂ q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → h * sc.T ^ 2 * Q₂ ≤ Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → envInProof ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ₂ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₂ x)) →
        Le zMod_2 (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun x => (ζ₂ x).toFamImpl)
          ((C * ResidueFamilyEstimates.oneInProof sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

set_option maxHeartbeats 800000 in
theorem gamSublatticeSub : NeZeroCondition_5 := by
  obtain ⟨cH, EqvSymCondition, hH⟩ := maxMono
  obtain ⟨gam_2, TorsionValuationSubringCondition, isOpenInProof_32⟩ := subfieldIdentityCoefficientNorm
  obtain ⟨cS, sublatticeSub, hCS, toBlocksInProof_2⟩ := EnvOneLeSqrtTheory.cardHMdef
  refine ⟨max cH (max gam_2 cS), 2 * |EqvSymCondition| + |TorsionValuationSubringCondition| * sublatticeSub + |TorsionValuationSubringCondition|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q Q₂ q₂ _ _ _ _ R₀ hN hR hOneLeMul_3 hQ hA1 hA2 hA3 hB1 hB2 frameInProof_3 hY
    hq1Impl hq2Impl hR₀ hPowBound_89 J ζ₂ hζ₂
  have nhdsInProof := ParWidthFactorialBoundTestData.mono (le_max_left _ _) hR
  have hRT := ParWidthFactorialBoundTestData.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := ParWidthFactorialBoundTestData.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN nhdsInProof hOneLeMul_3 hQ hA1 hA2 hA3 hB1 hB2 frameInProof_3 hY hR₀ hPowBound_89 J
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hMod := hrUnfold (q' := Q) hN.h_pos hN.hOneLeR R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl) le_rfl
  have ha : 0 ≤ 2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by
    have hh := hN.h_pos
    unfold artinLSeriesCutOutInWeight_3
    positivity
  have hTsubC := isOpenInProof_32 (σ := SubringOrderExponentTestData Φ β r) (g := matrixInProof_145 (β := β) h η k₀) hRT.env hRT.logInProof_10
    (fun x => PermCondition.ltSuccIffIsLt_3 hN.h_pos hN.hValuePos_2 hN.hValuePos hN.hLe_12 hN.hOneLeR hN.hValueNonpos x)
    hq1Impl hq2Impl hB2 frameInProof_3 hRT.hUSLePow ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · haveI : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    refine ⟨hTsubC.1, fun A X _ => ?_⟩
    have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = 0 := by rw [hM0Impl]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl
  have hLogEqLogLeLog_4 : 0 ≤ Real.log (FixMemMvPolynomialSymplecticGroup : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne FixMemMvPolynomialSymplecticGroup))
  have hSeq : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) = Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log FixMemMvPolynomialSymplecticGroup := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMaxEqMaxLe : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) := by rw [hSeq]; positivity
  have hS1 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [hSeq]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hMaxEqMaxLe
  have hSLImpl := toBlocksInProof_2 hN hRS hM1 hS0 hS1
  have hErrBound : ∀ {k k' : ℕ}, k ≤ k' → ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc k' := fun hk => by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have hSubalgebraEqLeTrans_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hLogHeightEqBy : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hPowEqPowLePowLeft_4 : ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 8 := hErrBound (by norm_num)
  have hPowEqPowLePowRight_12 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 8 := hErrBound (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ ZeroFreeHalfPlane.toFunToLex (Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : EqvSymCondition * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤
      |EqvSymCondition| * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self EqvSymCondition) hPowEqPowLePowLeft_4 hLogHeightEqBy (abs_nonneg _)) hs
  have a2 : EqvSymCondition * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤
      |EqvSymCondition| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : TorsionValuationSubringCondition * (2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + 2 * ZeroFreeHalfPlane.toFunToLex (Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)))) ≤
      |TorsionValuationSubringCondition| * (sublatticeSub * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hSLImpl (abs_nonneg _))
  have a4Impl : TorsionValuationSubringCondition * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤
      |TorsionValuationSubringCondition| * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self TorsionValuationSubringCondition) hPowEqPowLePowRight_12 hSubalgebraEqLeTrans_2 (abs_nonneg _)) hs
  have hIntegrableGtMul : |EqvSymCondition| ≤ 2 * |EqvSymCondition| + |TorsionValuationSubringCondition| * sublatticeSub + |TorsionValuationSubringCondition| := by
    have := abs_nonneg TorsionValuationSubringCondition
    have := mul_nonneg (abs_nonneg TorsionValuationSubringCondition) hCS
    linarith [abs_nonneg EqvSymCondition]
  have ackBound_2 : |EqvSymCondition| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤
      (2 * |EqvSymCondition| + |TorsionValuationSubringCondition| * sublatticeSub + |TorsionValuationSubringCondition|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIntegrableGtMul hp) hs
  refine FamilyOperations.actInProof hTsubC ?_
  linarith [a1, a2, a3, a4Impl, ackBound_2]

end ArtinLSeries.CutOutInWeightImpl.HPosCardEqZeroIffTheory
