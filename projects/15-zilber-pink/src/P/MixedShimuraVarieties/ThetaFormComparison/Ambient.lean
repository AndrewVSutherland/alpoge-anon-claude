import P.MixedShimuraVarieties.ThetaFormComparison.IocLeB
import P.MixedShimuraVarieties.MixedShimuraBounds.AddLeAddRightNonnegOfMulNonnegLeft
import P.MixedShimuraVarieties.AlgebraicSpecialization.MaxFactorial
import P.MixedShimuraVarieties.DatumProducts.ValuationRelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraBounds.Ambient
import P.MixedShimuraVarieties.ThetaFormComparison.MvPolynomialPowBound
import P.MixedShimuraVarieties.ThetaFormComparison.EvalEqFderiv
import P.MixedShimuraVarieties.MixedShimuraBounds.EquivFinCardBound
import P.MixedShimuraVarieties.ThetaFormComparison.CanonicalHeights
import P.MixedShimuraVarieties.CutOutByForms.BalSep
import P.MixedShimuraVarieties.ThetaFormComparison.AnalyticAtPiIffLaw
import P.MixedShimuraVarieties.ThetaFormComparison.IdealEqLog
import P.MixedShimuraVarieties.ThetaFormComparison.ProdMemF
import P.SiegelSubdomainBounds.SubdomainZilberPink.CommuteReflDen
import P.PureShimuraVarieties.SiegelSets.MemConnectedComponentInTop
import P.SiegelSubdomainBounds.SubdomainZilberPink.AevalIdentity

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
open PureShimuraBounds (submoduleCompletion casesZero)
open PureShimuraBounds.K.ForAllDataInProof MixedSiegelBounds.J
theorem ambientImpl_2 : frameInProof 6 1 SubringMvPolynomialCondition_6 := fun _ g _ => OfNatLeMemConnectedComponentInTheory.ambientImpl_2 g spanIdentityUniformPoints.pd (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfoldAllData ⟨⟩) MidExtTheory.pts MidExtTheory.gEqInl
theorem supIdentity : frameInProof 6 2 SubmoduleCardCondition_8 := mulEqDiagonal (i := 1) (fun _ g (p : _ ∧ _) => E.mvPolynomialPowBound submoduleFrameSubalgebra g p.1 p.2) (analyticAtGtPolynomial (fun _ g _ => PureShimuraBounds.SiegelSetBounds.OfNatLeMemConnectedComponentInTheory.y0Impl g) ambientImpl_2)
theorem aevalIdentityElim : SubringBaseCondition_2 := LieSubmoduleSubmoduleCondition.aevalIdentityElim submoduleFrameSubalgebra (ModSpecTheory.RelationTransGenCondition.rangeIdentity_2 (by decide))
theorem vEqZero : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition := SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero MidExtTheory.pts MidExtTheory.gEqInl
theorem idealEqLog : commuteInProof.PtsTailGtCondition := commuteInProof.idealEqLog submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds ⟨⟩)
theorem computableGt : commuteInProof.SubringSpanBoundCondition_2 := commuteInProof.computableGt submoduleFrameSubalgebra coefficientNormSubgroupRel PureShimura.InvariantKernel.T.cardPermSubgroup
theorem inlLeExp : commuteInProof.DynamicalSettingImpl := commuteInProof.inlLeExp submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds ⟨⟩) (coreCondition_20 ⟨⟩) (coreCondition_22 ⟨⟩) idealEqLog
theorem commuteReflMulIdentity (sep : commuteInProof.PolynomialNatDegreeCondition) : SubgroupPtsCondition_3 := by
  have li := PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval
  have comapIffValuation := PureShimuraBounds.B.convexOnIcc li
  have sp := PureShimuraBounds.B.TopHidingTheory.commuteRefl li
  have mulIdentity_28 := PureShimura.InvariantKernel.R.evalEqAlgebraMap PureShimuraBounds.B.J.subringSubringLie PureShimura.InvariantKernel.factorialHspan
  have starIdentity_2 := PureShimuraBounds.B.LinearCombinationApplySingleCastTheory.aevalIdentity_106 (SiegelZilberPink.coefficientNormInProof_6 ⟨⟩) (SiegelZilberPink.schemeSettingCoefficientNorm ⟨⟩) (SiegelZilberPink.allDataHselfUnfold ⟨⟩) (SiegelZilberPink.hselfUnfoldAllData ⟨⟩) (SiegelZilberPink.hselfUnfold_2 ⟨⟩) (SiegelZilberPink.mvPolynomialInProof_62 ⟨⟩) (SiegelZilberPink.mvPolynomialHcMin_3 ⟨⟩) MidExtTheory.pts MidExtTheory.gEqInl li
    (PureShimuraBounds.B.LinearCombinationApplySingleCastTheory.den (SiegelZilberPink.coefficientNormInProof_6 ⟨⟩) (SiegelZilberPink.hselfUnfoldAllData ⟨⟩) (SiegelZilberPink.mvPolynomialInProof_62 ⟨⟩) (SiegelModularVarieties.MumfordTateBounds.leRfl_6 (SiegelZilberPink.hselfUnfold_2 ⟨⟩) SiegelModularVarieties.coefficientNormSubmodule)) SiegelModularVarieties.coefficientNormSubmodule
  have evalEqFderiv : frameInProof 6 1 SubringCharZeroCondition := fun _ g _ => E.evalEqFderiv submoduleFrameSubalgebra g
  have prodLePow : frameInProof 6 1 MatrixMorGtCondition := fun F g _ => ArithmeticActionDenCondition.equivFinCardBound submoduleFrameSubalgebra lieCanonicalHeights MidExtTheory.pts detEqFromCols coefficientNormSubgroupRel subgroupRelFderivIdentity_2.good denIsIntegral comapIffValuation (PureShimuraBounds.B.TransLeTransEqTheory.colLeSpan SiegelModularVarieties.cardFactorial_3 SiegelModularVarieties.hcCardFactorial)
    PureShimura.InvariantKernel.T.cardPermSubgroup starIdentity_2 F g
  have g := PureShimuraBounds.J.submoduleCompletion_7 (m := 6) le_rfl
  have g2 := PureShimuraBounds.J.submoduleCompletion_4 g 2
  obtain ⟨a, b, c⟩ := analyticAtGtPolynomial supIdentity (analyticAtGtPolynomial (up evalEqFderiv 6 2) (up prodLePow 6 2)) _ g le_rfl
  exact satBalPairIdentityMap inrBound _ g2 (fun R r => (PureShimuraBounds.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) a b c
    (commuteInProof.canonicalHeights_10 submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds ⟨⟩) idealEqLog coefficientNormSubgroupRel li comapIffValuation sp mulIdentity_28 PureShimura.InvariantKernel.T.cardPermSubgroup _ g2)
    (commuteInProof.FunLeftInjectiveOfSurjectiveExistsTheory.secSep submoduleFrameSubalgebra lieCanonicalHeights SiegelOptimalBounds.rangeIdentity_2 (ambientCoreCondition ⟨⟩) (coreCondition_7 ⟨⟩) aevalIdentityElim (OptimalSubvarieties.matrixInProof_45.SubmoduleCondition.valGt submoduleFrameSubalgebra.G submoduleFrameSubalgebra.l submoduleFrameSubalgebra.k submoduleFrameSubalgebra.b coefficientNormSubgroupRel pairIdentity_2.alg valueEqZero_24.pair) (finrankIdentityIdealIdentity logLeFinrank) vEqZero
      computableGt (commuteInProof.freeAlgebraLePow lieCanonicalHeights.lv coefficientNormSubgroupRel comapIffValuation sp mulIdentity_28 PureShimura.InvariantKernel.T.cardPermSubgroup) (commuteInProof.sSupInsert li) inlLeExp sep
      (commuteInProof.ValuationMatrixCondition.submoduleInProof_394 (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfoldAllData ⟨⟩) submoduleFrameSubalgebra.l.extInProof_9 MidExtTheory.pts denIsIntegral) _ g2)
end MixedShimuraBounds.J
