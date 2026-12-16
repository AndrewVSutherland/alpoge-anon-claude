module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RampProfileBounds.ElimNeZeroCondition3
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroCondition2
public import P.ResidueBoxProfiles.RampProfileBounds.ElimNeZeroCondition4
public import P.ResidueBoxProfiles.RampProfileBounds.UnivLeCard
public import P.ResidueBoxProfiles.RampProfileBounds.CardFintCondition
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def ElimNeZeroCondition_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {q₁ elimInProof_9 q₂ : ℕ} [NeZero q₁] [NeZero elimInProof_9] [NeZero q₂] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ elimInProof_9 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
      ∀ ζ₂ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₂ x)) →
        Le zMod_2 (famBox_3 h elimInProof_9 R₀ (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)) (FamImpl.productSubmodules fun x => (ζ₂ x).toFamImpl)
          ((C * ResidueFamilyEstimates.oneInProof sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

set_option maxHeartbeats 800000 in
theorem etaleCoordinatesCardHMdef : ElimNeZeroCondition_2 := by
  obtain ⟨isAdicCompleteIdeal_2, CA, hCA, hA⟩ := HPosCardEqZeroIffTheory.gamSublatticeSub
  obtain ⟨cBImpl, CardBoxCondition, hCB, hB⟩ := EnvToNNRealPosTheory.hCMaxMaxElim
  obtain ⟨subalgebraMatrixOfReal, etaleCoordinates, hCE, hE⟩ := EnvOneLeSqrtTheory.cardHMdef
  obtain ⟨continuousGtFderiv, hD⟩ := EnvLogAbsTheory.maxElim_2 CardBoxCondition
  refine ⟨max isAdicCompleteIdeal_2 (max cBImpl (max continuousGtFderiv subalgebraMatrixOfReal)), CA + 2 * CardBoxCondition + etaleCoordinates, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc q₁ elimInProof_9 q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ hNormStrictBound hR₀ hPowBound_89 ζ hζ ζ₂ hζ₂
  have hRA := ParWidthFactorialBoundTestData.mono (le_max_left _ _) hR
  have hAlgebraMapMemO := ParWidthFactorialBoundTestData.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRD := ParWidthFactorialBoundTestData.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := ParWidthFactorialBoundTestData.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q₂),
      Function.Bijective fun b : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) => zMod_2 b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod elimInProof_9), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [zMod_2] using this
    · simp [zMod_2]
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · haveI : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = 0 := by rw [hM0Impl]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl
  obtain ⟨Q₂, Q, FixMemMvPolynomialSymplecticGroup, hCastPosIdentity_3, hAevalGtElim, hCastPosIdentity_8, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4, modelInProof_5, modelInProof_8, hCardBound_3, hAddLeC, hMapMax, hModelSize, hSubmoduleMatrixEqAddBound, hJImpl⟩ :=
    hD hN hRD hq₁ hq₂ hz₁ hz₂ hNormStrictBound
  haveI : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  haveI : NeZero FixMemMvPolynomialSymplecticGroup := ⟨hCastPosIdentity_8.ne'⟩
  obtain ⟨J⟩ := hJImpl
  have locInProof_63 := hA hN hRA m1 prodEqMul modelInProof_3 modelInProof_4 modelInProof_5 hAddLeC hMapMax hModelSize sizeInProof hz₂ hSubmoduleMatrixEqAddBound hR₀ hPowBound_89 J ζ₂ hζ₂
  have hlowerEq := hB hN hAlgebraMapMemO hM1 m1 hq₁ maxLeMaxRightMap modelInProof modelInProof_3 lieInProof_5 modelInProof_4 modelInProof_5 hz₁ modelInProof_8 hCardBound_3 hNormStrictBound hR₀ hPowBound_89 J ζ hζ
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hn : CondSuccCondition (distDistBound 1 Prod.fst (comapSubmodule (fun p : (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) ×
        (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) => zMod_2 p.1 p.2)
        (OneDivLeOneDivOfLeCoeNonnegTheory.zModGt_19 (q := fun _ : SubringOrderExponentTestData Φ β r => Q) (fun _ => elimInProof_9))
        (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))))
      (distDistBound 1 Prod.fst (comapSubmodule Prod.snd toFunInvFunMap (famBox_3 h elimInProof_9 R₀ (FamImpl.productSubmodules fun x => (ζ x).toFamImpl))))
      (CardBoxCondition * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
    intro X hX
    have h1 := hlowerEq (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((famBox_3 h Q R₀ _).Y (fun o => zMod_2 (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (X o).1))
      ((famBox_3 h elimInProof_9 R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have hLogEqLogLeLog_4 : 0 ≤ Real.log (FixMemMvPolynomialSymplecticGroup : ℝ) := Real.log_nonneg (by exact_mod_cast hCastPosIdentity_8)
  have hSeq : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) = Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log FixMemMvPolynomialSymplecticGroup := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := hrUnfold (q' := Q) hN.h_pos hN.hOneLeR R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl) le_rfl
  have hM0Impl : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) := by rw [hSeq]; positivity
  have hS1 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [hSeq]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hM0Impl
  have toBlocksInProof_2 := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * elimInProof_9 := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := ProdSubtypeFstEquivSubtypeProdFunTheory.univLeCard_20 (σ := SubringOrderExponentTestData Φ β r) (Q := Q) (elimInProof_9 := elimInProof_9) (q₂ := q₂) ht
  have inlInProof_57 : 0 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hT0Impl]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := actInProof_5 (act := zMod_2) (act' := zMod_2) hbij
    (OneDivLeOneDivOfLeCoeNonnegTheory.zModGt_19 (q := fun _ : SubringOrderExponentTestData Φ β r => Q) (fun _ => elimInProof_9)) 1 hn hMod inlInProof_57 hτ1 (by convert hτ using 2 <;> simp) locInProof_63
  refine ⟨hdesc.1, fun A X modInProof => (hdesc.2 A X modInProof).trans ?_⟩
  have hη : 0 ≤ η := hN.hValuePos_2.le
  have hx : 0 ≤ (2 * CardBoxCondition + etaleCoordinates) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [toBlocksInProof_2, hx]

end ArtinLSeries.CutOutInWeightImpl
