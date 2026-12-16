import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MumfordTateHeights.EffectiveLieBounds.RBoundContainsSpecialLinear
import P.MixedShimuraVarieties.AlgebraicSpecialization.PowerSeries
import P.SiegelModularVarieties.AnalyticDiscs.OfFiniteCastNonneg

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem impInProof_15 : OptimalSubvarieties.ContainsSpecialLinearCardCondition_15 := fun κ _ R a b => (OptimalSubvarieties.PolynomialBounds.elimCard_7 κ R a b).imp fun _ x => ⟨SiegelOptimalBounds.up x.1, x.2⟩

theorem submoduleCondition_4 : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearCardCondition_18 :=
  OptimalSubvarieties.ThetaGaloisOrbits.coefficientNormInProof_32 (frameInProof_61 ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfoldAllData ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) (idealConditionIdealCondition ⟨⟩)
    (idealCondition_3 ⟨⟩) (allDataSubmoduleMatrix ⟨⟩) (idealConditionAllData ⟨⟩) (idealCondition_2 ⟨⟩) (submoduleMatrixIdealCondition_7 ⟨⟩) (allDataHconnKey ⟨⟩)
    (submoduleMatrixAllData ⟨⟩) (submoduleMatrix_76 ⟨⟩) (submoduleMatrixIdealCondition_6 ⟨⟩) (hconnRangeIdealCondition ⟨⟩) (idealConditionSubmoduleMatrix ⟨⟩) (hconnRangeIdealCondition_2 ⟨⟩)
    (subfieldInProof_54 ⟨⟩) (leastLieCoefficientNorm ⟨⟩) (keyMonCoefficientNorm ⟨⟩) (OptimalSubvarieties.EffectiveLieBounds.existsValuationSubringMatrix) (OptimalSubvarieties.ThetaGaloisOrbits.impInProof_6 impInProof_15) (OptimalSubvarieties.ThetaGaloisOrbits.ofFiniteCastNonneg hcAddBound)

theorem condExacts (prodImage : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition) : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearValuation ∧ OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearNumberField_2 ∧ OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition_2 :=
  OptimalSubvarieties.ThetaGaloisOrbits.powerSeries_8 (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (frameInProof_61 ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfoldAllData ⟨⟩) (hselfUnfold_2 ⟨⟩)
    (hselfUnfold_3 ⟨⟩) (N.polynomialIdentity_11) (idealConditionAllData ⟨⟩) (submoduleMatrixAllData ⟨⟩) (allDataHcomapRange ⟨⟩) (submoduleField_4 ⟨⟩)
    (coefficientNormSubmoduleMatrix ⟨⟩) (submoduleMatrixCoefficientNorm_6 ⟨⟩) (hscalarSubmoduleField ⟨⟩) (submoduleSubmoduleExt_3 ⟨⟩) (submoduleSubmoduleExt ⟨⟩) (submoduleSubmoduleExt_2 ⟨⟩)
    (matrixValuation_2 ⟨⟩) (subgroupIdealCondition_3 ⟨⟩) (subgroupSubmoduleFrame_2 ⟨⟩) (subgroupSubmoduleFrame ⟨⟩) (subgroupIdealCondition_2 ⟨⟩)
    (summableBoundMatrixValuation ⟨⟩) (fixElimAdjoinMembership ⟨⟩) (hTRatValuationIdentity ⟨⟩) (coefficientNormSubgroup ⟨⟩) (hcoordEach_5 ⟨⟩)
    (coefficientNormAllData ⟨⟩) (coefficientNormInProof_8 ⟨⟩) (ncardCardIdealCondition ⟨⟩) (idealConditionCoefficientNorm ⟨⟩) (forAllDataStar ⟨⟩) (idealConditionAll ⟨⟩)
    (allSubgroupRel ⟨⟩) (valuationIdentityAll ⟨⟩) (GaloisOrbitLemmas.finrankCard GaloisOrbitLemmas.G.mulIdentityOneIdentity) (SiegelOptimalBounds.subgroupForAllData) (SiegelOptimalBounds.subgroupSubmodule_2) (GaloisOrbitLemmas.I.leTransAeval
    (SiegelZilberPink.subgroupRel ⟨⟩) (forAllDataStar ⟨⟩)) (GaloisOrbitLemmas.CardBallCondition.leTransMulIdentity) (impInProof_15) (hcAddBound) (hcSubalgebra) (OptimalSubvarieties.ThetaGaloisOrbits.gramCardAIdentity) (submoduleCondition_4) (prodImage)

theorem addPosCard (n : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition) {j : ℕ} (hj : j ≤ 55)
    (evalEqFderiv : ∀ g M, subringInProof 8 g M → ∀ r R, repEqTop g r M R → OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearCharZero_6 g r M (SiegelOptimalBounds.E j R)) :
    SubringSubCondition_5 :=
  OptimalSubvarieties.EffectiveLieBounds.rBoundContainsSpecialLinear_2 (submoduleExt_2 ⟨⟩) (submoduleField_4 ⟨⟩) (hscalarSubmoduleField ⟨⟩) (coefficientNormSubgroup_2 ⟨⟩) (boundBoundCoefficientNorm ⟨⟩) (condExacts n).1
    (condExacts n).2.1 (condExacts n).2.2 (OptimalSubvarieties.EffectiveLieBounds.prodIdentityExtTUCondition (submoduleExt_2 ⟨⟩) (coefficientNormIdeal ⟨⟩) (boundBoundCoefficientNorm ⟨⟩) (tUCondition_2 ⟨⟩)
    (submoduleField_4 ⟨⟩) (submoduleInProof_385 ⟨⟩) (submoduleInProof_444 ⟨⟩) (submoduleInProof_354 ⟨⟩)) hj prodIdentity_5 evalEqFderiv

end MixedSiegelBounds.J
