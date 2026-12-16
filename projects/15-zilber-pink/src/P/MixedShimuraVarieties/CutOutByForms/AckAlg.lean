import P.MixedShimuraVarieties.MixedCaseAssembly.IndexMatrixCondition
import P.MixedShimuraVarieties.CutOutByForms.CenterInvariant2
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan
import P.PureShimuraBounds.AlgebraicPointConditions.ModelIffSubMembership
import P.SiegelSubdomainBounds.SubdomainZilberPink.SumBoundExistsPowLtOfLtOne
import P.MixedShimuraVarieties.ThetaFormComparison.CommuteRefl
import P.MixedShimuraVarieties.CutOutByForms.ModExistsDim
import P.MixedShimuraVarieties.CutOutByForms.ValuationRelativeInequalityAt
import P.MixedShimuraVarieties.CutOutByForms.SubringCondition
import P.MixedShimuraVarieties.CutOutByForms.ModModel
import P.MixedShimuraVarieties.LieAlgebraLifts.ForallUpdateIffUpdate
import P.MixedShimuraVarieties.CutOutByForms.LowGen
import P.MixedShimuraVarieties.CutOutByForms.AutGrp
import P.MixedShimuraVarieties.CutOutByForms.RangeIdentityPderivIdentity
import P.MixedShimuraVarieties.CutOutByForms.Sound
import P.MixedShimuraVarieties.CutOutByForms.AckBal
import P.MixedShimuraVarieties.CutOutByForms.ModelFull
import P.MixedShimuraVarieties.CutOutByForms.EvalRenameModel

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
theorem centerInvariant : hImageDisjoint := MvPolynomialSubgroupCondition_13.lowGen submoduleFrameSubalgebra.G SiegelOptimalBounds.rangeIdentity_2 MixedSiegelBounds.K.valuationLtOne (SiegelZilberPink.subgroupRel ⟨⟩) SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.subInProof_7
theorem rangeIdentityCoreCondition (t : MatrixUnivCondition) : MatrixSubmoduleCondition_12 := B.modModel submoduleFrameSubalgebra lieCanonicalHeights SiegelOptimalBounds.rangeIdentity_2 (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (B.detEqFromCols submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 ⟨⟩)) t
theorem valuationRelativeInequalityAt : BaseMatrixCondition := R2Impl.valuationRelativeInequalityAt submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 ⟨⟩) (coreConditionPts ⟨⟩) (coreCondition_14 ⟨⟩)
theorem rangeIdentityPderivIdentity : ModelSubmoduleCondition_7 := CharZeroSubmoduleCondition.rangeIdentityPderivIdentity SiegelOptimalBounds.rangeIdentity_2 (matrixProjectiveVarieties ⟨⟩)
theorem pderivIdentity_3 : SubmoduleSymCondition_2 := CharZeroSubmoduleCondition.pderivIdentity_3 submoduleFrameSubalgebra (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (normBoundCoreCondition ⟨⟩)
theorem ixImpl : OneCardCondition := comapDistinct submoduleFrameSubalgebra lieCanonicalHeights (normBoundCoreCondition_2 ⟨⟩) (projectiveVarietiesMulMembership ⟨⟩) (coreConditionSubring ⟨⟩) (subgroupEquivUniformBounds ⟨⟩) (matrixProjectiveVarieties ⟨⟩) (subringCoreCondition ⟨⟩)
theorem mvPolynomialEqAeval : SubmoduleCondition_6 := P.mvPolynomialEqAeval submoduleFrameSubalgebra.G submoduleFrameSubalgebra.k submoduleFrameSubalgebra.h0 MixedSiegelBounds.K.valuationLtOne MixedSiegelBounds.K.topEqAlg (ToFiniteDimensionalCoeffRenameNeTheory.detIdentityContainsSpecialLinear PureShimuraBounds.K.ForAllDataInProof.denIsIntegral PureShimuraBounds.K.ForAllDataInProof.colLeSpan PureShimuraBounds.K.ForAllDataInProof.detIdentity_2)
theorem existsIsAlgebraicFieldIntermediate : SubringConditionAevalIdentity := P.existsIsAlgebraicFieldIntermediate submoduleFrameSubalgebra.G submoduleFrameSubalgebra.h0
theorem sumBoundExistsPowLtOfLtOne : PureShimuraBounds.B.CardConditionSubmonoidEndCondition_2 := PureShimuraBounds.B.sumBoundExistsPowLtOfLtOne MidExtTheory.gEqInl PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval (PureShimuraBounds.B.TopHidingTheory.commuteRefl PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval)
theorem abcStatementUniform (t : MatrixUnivCondition) (s : IsAlgClosedIntermediateField) (d : MonotoneConstantFamilyCondition) (h : ∃ S, ContainsSpecialLinearCondition S) : SubgroupPtsCondition_2 := h.elim fun S e =>
  R2Impl.subringCondition_11 lieCanonicalHeights.base (normBoundCoreCondition_2 ⟨⟩) (projectiveVarietiesMulMembership ⟨⟩) valuationRelativeInequalityAt rangeIdentityPderivIdentity pderivIdentity_3 s ixImpl d S (R2Impl.modExistsDim submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (ambientCoreCondition ⟨⟩) SiegelOptimalBounds.rangeIdentity_2
    (SiegelZilberPink.subgroupRel ⟨⟩) PureShimuraBounds.U.finrankEqSubmodule t valuationRelativeInequalityAt (rangeIdentityCoreCondition t) centerInvariant S (clsConditionCoreConditionMap ⟨⟩ S e))
theorem satBalPairIdentityMap (s : IsAlgClosedIntermediateField) (F : ℕ → ℕ) (g : PureShimuraBounds.submoduleCompletion F) (l : ∀ R, PureShimuraBounds.ContainsSpecialLinearImpl R → F R ≤ ack 11 R) :
    SubmoduleCardCondition_8 F → SubringCharZeroCondition F → MatrixMorGtCondition F → MvPolynomialSubmoduleCondition_6 F → SubmoduleMatrixCondition_16 F → SubgroupPtsCondition_3 :=
  MapsIsHomogeneousXPowTheory.satBal submoduleFrameSubalgebra MixedSiegelBounds.J.coefficientNormSubgroupRel MixedSiegelBounds.J.pairIdentity_2.alg MidExtTheory.gEqInl PureShimuraBounds.K.ForAllDataInProof.denIsIntegral rangeIdentityPderivIdentity s ixImpl sumBoundExistsPowLtOfLtOne (MixedSiegelBounds.J.keyTraceIdentity MixedSiegelBounds.J.sumMemSubmodule_2 MixedSiegelBounds.J.centerInvariant) F g l
end MixedShimuraBounds.J
