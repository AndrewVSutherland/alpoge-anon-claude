import P.SiegelSubdomainBounds.SubdomainZilberPink.ArithmeticAction
import P.SiegelSubdomainBounds.SubdomainZilberPink.AdjoinEqTop
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.AdjoinEqTop
import P.SiegelSubdomainBounds.SubdomainZilberPink.IsSymmEqFromRows
import P.SiegelSubdomainBounds.SubdomainZilberPink.SingleMembership2
import P.SiegelSubdomainBounds.SubdomainZilberPink.AbsLeColApply
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Chart
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.InstNoIndexOfNat
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.MatrixMulTraceMulCycle
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules2
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ToRPi
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ToRW
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.CenterInvariant2

set_option autoImplicit false
namespace SymplecticEmbeddingZilberPink.ArithmeticCondition_6
open SiegelZilberPink

theorem differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2 := MapContinuousIsBoundedSMulTheory.differentiableAtGtFderiv (coefficientNormInProof_6 ⟨⟩) (hselfUnfold_6 ⟨⟩) (hselfUnfold_5 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩)
theorem iffClosedForms : SubMembershipClosedCondition := AbsLeDiagNonnegTheory.iffClosedForms differentiableAtGtFderiv
theorem cardLePow_13 : CoeffConditionUniformPointsCondition := NormalCoreNormalCoreLeTheory.adjoinEqTop_6 (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (submoduleMatrix_38 ⟨⟩) (submoduleMatrix_40 ⟨⟩) iffClosedForms
  (CompDifferentiableOnSqLeSqTheory.isSymmEqFromRows SubdomainZilberPink.ArithmeticCondition_6.isNonarchimedeanIff SubdomainZilberPink.ArithmeticCondition_6.arithmeticActionImpl iffClosedForms) arithmeticConditionArithmetic.singleMembership
theorem pts : FamIsAlgClosedCondition := VecDotProductVecVecEqZeroIffTheory.cardEqMinpoly (coefficientNormInProof_6 ⟨⟩) (hselfUnfoldAllData ⟨⟩) (hselfUnfold_3 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) (allDataSubmoduleMatrix_2 ⟨⟩)
theorem gEqInl : ForAllDataFrameCondition_2 := SmulOfPreconnectedSpaceTheory.gEqInl (coefficientNormInProof_6 ⟨⟩) (hselfUnfoldAllData ⟨⟩)

theorem rootInProof_4 : SubgroupFormsCondition :=
  ToROfAssociativeAlgebraTheory.adjoinEqTop_12 (coefficientNormInProof_6 ⟨⟩) differentiableAtGtFderiv cardLePow_13 (B.linearIndependentMemSubmodule (coefficientNormInProof_6 ⟨⟩) (hselfUnfoldAllData ⟨⟩)) pts gEqInl (ToCConjOfRealTheory.vEqZero pts gEqInl) (RankConjTransposeMulSelfMatrixConjTheory.isUnitIffEval (coefficientNormInProof_6 ⟨⟩) pts)
    (U.idealIdentityArithmeticAction (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (hselfUnfoldAllData ⟨⟩) (schemeSettingHcHbase ⟨⟩) (mvPolynomialInProof_171 ⟨⟩) (hcMinCoefficientNorm ⟨⟩) pts)
    (FiniteIndexOfFiniteQuotientZeroTheory.uniformBounds_7 (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (allDataHselfUnfold ⟨⟩) pts gEqInl)
    (MapLieAddMemIffLeftTheory.mulIdentity_75 (coefficientNormInProof_6 ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfoldAllData ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) pts)

end SymplecticEmbeddingZilberPink.ArithmeticCondition_6
