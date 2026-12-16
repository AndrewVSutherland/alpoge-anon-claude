import P.MixedShimuraVarieties.ThetaFormComparison.ComputableGt
import P.MixedShimuraVarieties.ThetaFormComparison.FreeAlgebraLePow2
import P.MixedShimuraVarieties.ThetaFormComparison.SSupInsert
import P.MixedShimuraVarieties.ThetaFormComparison.NeZeroPowLaw
import P.MixedShimuraVarieties.ThetaFormComparison.SubmoduleSystemMatrixConditionMono

set_option autoImplicit false
namespace MixedShimuraBounds.commuteInProof
open MixedShimura PureShimuraBounds.B
theorem canonicalHeights_10 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) (finrankEqProd : PtsTailGtCondition) (go : MixedSiegelBounds.SubringSubCondition_2) (li : CardCondition_2) (comapIffValuation : SubmonoidEndCardConditionCondition) (sp : ValuationConditionLieCondition) (mulIdentity_28 : SubmonoidEndIntermediateField_3) (mu : CardFactorialCondition) :
    ∀ F, PureShimuraBounds.submoduleCompletion F → MvPolynomialSubmoduleCondition_6 F :=
  equivFinStarIdentity a.b.hB1 a.l.lieCondition (computableGt a go mu) (freeAlgebraLePow x.lv go comapIffValuation sp mulIdentity_28 mu) (sSupInsert li) (adjoinEqIntermediateField a x auImpl finrankEqProd)
end MixedShimuraBounds.commuteInProof
