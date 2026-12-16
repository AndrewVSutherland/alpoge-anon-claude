import P.SiegelModularVarieties.NoetherianClosedSets.AllData
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Top
import P.MixedShimuraVarieties.MixedSiegelBounds.DualDualConeConditionFreeRingData
import P.SiegelThetaBounds.IntegralClosureBounds.SubsemiringDepEqMul
import P.MixedShimuraVarieties.MixedSiegelBounds.HaveIConn
import P.MixedShimuraVarieties.CutOutByForms.WIsLeast
import P.MixedShimuraVarieties.AlgebraicSpecialization.CancelLeadsLeadingCoeff
import P.MumfordTateHeights.ThetaValueBounds.PureLowLeAddRight
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankIdentityIdealIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.MuOfAssociativeAlgebra
import P.SiegelSubdomainBounds.SiegelReductionTheory.PowNormalizer

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem coefficientNormSubgroupRel_3 : G.SubringValuationConditionCondition_2 :=
  G.valuationConditionConn (SiegelZilberPink.coefficientNormInProof_6 ⟨⟩) (SiegelZilberPink.schemeSettingCoefficientNorm ⟨⟩) (SiegelZilberPink.allDataSubmoduleMatrix ⟨⟩) (SiegelZilberPink.allDataSubmoduleMatrix_3 ⟨⟩)
    (SiegelZilberPink.idealConditionCoefficientNorm_3 ⟨⟩) (SiegelZilberPink.submoduleMatrixIdealCondition_10 ⟨⟩) (SiegelZilberPink.idealConditionDenSym_2 ⟨⟩) (SiegelZilberPink.subgroupRel ⟨⟩)

theorem coefficientNormSubgroupRel : SubringSubCondition_2 :=
  G.leAddRightValuationCondition (SiegelZilberPink.coefficientNormInProof_6 ⟨⟩) (SiegelZilberPink.schemeSettingCoefficientNorm ⟨⟩) (SiegelZilberPink.allDataSubmoduleMatrix ⟨⟩) (SiegelZilberPink.allDataSubmoduleMatrix_3 ⟨⟩)
    (SiegelZilberPink.idealConditionCoefficientNorm_3 ⟨⟩) (SiegelZilberPink.submoduleMatrixIdealCondition_10 ⟨⟩) (SiegelZilberPink.idealConditionDenSym_2 ⟨⟩) (SiegelZilberPink.subgroupRel ⟨⟩) (SiegelOptimalBounds.J.iffSchemeSetting)
    (MumfordTateBounds.cardMembershipSubmoduleMatrix SiegelOptimalBounds.J.subIffFrame SiegelOptimalBounds.sumMemSubmodule_2.toSubmoduleLieMem) (SiegelOptimalBounds.sumMemSubmodule_2.eqn (SiegelZilberPink.powerSeriesSubIff ⟨⟩) SiegelOptimalBounds.sumMemSubmodule_2.cut) (SiegelOptimalBounds.J.subIff_4)

theorem algebraMapMapRingHom {n : ℕ} (hn : 5 ≤ n) : G.DualDualConeConditionFreeRingData (n + 1) :=
  have inrLeValuation := coefficientNormCount ⟨⟩
  have l := submoduleFrame_3 ⟨⟩
  have b := tUConditionSubmoduleFrame ⟨⟩
  have go := G.monoLeRfl_8 coefficientNormSubgroupRel_3 (hn.trans n.le_succ)
  have al := OptimalSubvarieties.C.infinitePlaceInProof_25 inrLeValuation l b.hB1 go b.extInProof_2 b.conjInProof_29 b.conjInProof b.conjInProof_28 b.extInProof_5 b.conjInProof_4
  have fa := OptimalSubvarieties.UniformizingMaps.infinitePlaceInProof_22 OptimalSubvarieties.UniformizingMaps.mvPolynomialIffEval (extInProof_68 ⟨⟩) go
  have ju := OptimalSubvarieties.infinitePlaceInProof_18 inrLeValuation l (submoduleFrame_6 ⟨⟩) b (subalgebraInProof_114 ⟨⟩) go al fa.1
  have jt := OptimalSubvarieties.infinitePlaceInProof_17 inrLeValuation l b go al
  ⟨go, OptimalSubvarieties.C.infinitePlaceInProof_21 inrLeValuation l b.hB1 go b.extInProof_2 b.extInProof_5, al, OptimalSubvarieties.C.infinitePlaceInProof_19 inrLeValuation l b.hB1 (G.monoLeRfl_8 coefficientNormSubgroupRel_3 hn) b.extInProof_2 b.conjInProof b.extInProof_5,
    fa.1, fa.2, ju, jt, OptimalSubvarieties.infinitePlaceInProof_20 inrLeValuation l b go ju jt, OptimalSubvarieties.ThetaGaloisOrbits.K.infinitePlaceInProof_24 _⟩

theorem pairIdentity_2 : G.DualDualConeConditionFreeRingData 6 := algebraMapMapRingHom le_rfl
theorem valueEqZero_24 : G.DualDualConeConditionFreeRingData 7 := algebraMapMapRingHom (by norm_num)
theorem subgroupRelFderivIdentity : G.DualDualConeConditionFreeRingData 8 := algebraMapMapRingHom (by norm_num)
theorem subgroupRelFderivIdentity_2 : G.DualDualConeConditionFreeRingData 9 := algebraMapMapRingHom (by norm_num)
theorem arithmeticPointsSubgroupRel : H.MvPolynomialContainsSpecialLinear_2 (SiegelOptimalBounds.iteratedTower 20) := G.arithmeticPoints_3 (SiegelZilberPink.subgroupRel ⟨⟩)
theorem polySubmoduleCompletion : H.SubringNumberFieldCondition_6 := G.rBoundCardNe (submoduleField_4 ⟨⟩)
theorem fderivIdentity : H.IdealValuationSubringCondition := G.subsemiringDepEqMul valueEqZero_24.redInProof_8
theorem pureLowMono : L.SubringNumberFieldCondition_4 := L.pureLowMono (submoduleExt_2 ⟨⟩) (submoduleInProof_304 ⟨⟩) coefficientNormSubgroupRel
theorem prodIdentity_5 (g M : ℕ) (l : subringInProof 8 g M) : OptimalSubvarieties.ThetaGaloisOrbits.Lw g M := G.subringValuationCondition coefficientNormSubgroupRel_3 SiegelOptimalBounds.J.iffSchemeSetting (l.mono (by norm_num) le_rfl)
  (L.pureLowLeAddRight (submoduleExt_2 ⟨⟩) (submoduleInProof_304 ⟨⟩) coefficientNormSubgroupRel (l.adjoinIdentity_2.mono (by norm_num) le_rfl))
theorem hcAddBound : OptimalSubvarieties.ContainsSpecialLinearLieCondition_4 :=
  OptimalSubvarieties.PolynomialBounds.hcAddBound (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialHcMin_2 ⟨⟩) (mvPolynomialHcMin ⟨⟩) (allDataZmultiples ⟨⟩) (coefficientNormInProof_16 ⟨⟩)
    (coefficientNormInProof_23 ⟨⟩) (coefficientNormInProof_28 ⟨⟩) (coefficientNormInProof_13 ⟨⟩) (coefficientNormHselfUnfold_10 ⟨⟩) (leastLieCoefficientNorm ⟨⟩)
theorem hcSubalgebra : OptimalSubvarieties.ContainsSpecialLinearLieCondition :=
  OptimalSubvarieties.PolynomialBounds.hcSubalgebra (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialHcMin_2 ⟨⟩) (mvPolynomialHcMin ⟨⟩) (allDataZmultiples ⟨⟩) (coefficientNormInProof_16 ⟨⟩)
    (coefficientNormInProof_23 ⟨⟩) (coefficientNormInProof_28 ⟨⟩) (coefficientNormInProof_13 ⟨⟩) (coefficientNormHselfUnfold_10 ⟨⟩) (leastLieCoefficientNorm ⟨⟩)

structure TopGoodCutEqnData : Prop where
  iso : ContainsSpecialLinearCardCondition_2
  cutExistsInjective : SubringMvPolynomialCondition_2
  logLeFinrank : SubringMvPolynomialCondition_5
  cutHsPolynomialIdentity : SubringConditionUnivCondition
  hb : SubringConditionMvPolynomial_2
  idealMembership : SubringSubCondition_5
  rBoundContainsSpecialLinear : SubringConditionAevalIdentity_2
  sl : SubringSubCondition_6
  pair : SubringLieCondition_5
  isIntegralDistinct : SubringSubCondition_7
  existsIsAlgebraicFieldIntermediate : ModelSpecCondition_6
  size : ∀ g M r 𝔲 (D : OptimalSubvarieties.distLeAdd g r M 𝔲) R, subringInProof 9 g M → repEqTop g r M R → D.EncArrTopEncData (OptimalSubvarieties.detEqUniv g r) (SiegelOptimalBounds.E 9 R)

theorem finrankIdentityIdealIdentity (c : SubringMvPolynomialCondition_5) : SubringConditionNcardCondition :=
  S.finrankIdentityIdealIdentity SiegelOptimalBounds.rangeIdentity_2 (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) N.polynomialIdentity_11 coefficientNormSubgroupRel c pairIdentity_2.alg hcSubalgebra

theorem haveIConnAlg (o : TopGoodCutEqnData) : SubringConditionCondition :=
  containsSpecialLinearMono (coefficientNormSubmoduleFrame_3 ⟨⟩) (G.haveIConn subgroupRelFderivIdentity_2.alg o.size)
    (o.existsIsAlgebraicFieldIntermediate K.valuationLtOne o.iso o.cutExistsInjective o.cutHsPolynomialIdentity o.rBoundContainsSpecialLinear (o.isIntegralDistinct o.cutHsPolynomialIdentity o.hb o.idealMembership) o.sl o.pair) (finrankIdentityIdealIdentity o.logLeFinrank)
    (A.all SiegelOptimalBounds.rangeIdentity_2 (submoduleCoefficientNorm_2 ⟨⟩))

theorem schemeSettingTop (o : TopGoodCutEqnData) : SubMembershipSubgroupCondition_2 ∧ SubMembershipSubgroupCondition_4 :=
  OptimalSubvarieties.JacobiForms.rootInProof_2 (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) (idealConditionCoefficientNorm_4 ⟨⟩) coefficientNormSubgroupRel pairIdentity_2.alg pairIdentity_2.valueEqZero_17
    (haveIConnAlg o)

end MixedSiegelBounds.J
