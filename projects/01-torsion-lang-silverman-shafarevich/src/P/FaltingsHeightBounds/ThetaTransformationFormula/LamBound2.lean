module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HboundFractionRing
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HboundAdjoin
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HrootsFiniteType
public import P.FaltingsHeightBounds.ThetaTransformationFormula.BasisMonomialsFrame
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LcmLcmPos
public import P.FaltingsHeightBounds.ThetaTransformationFormula.IdealOfRealHom
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HconstMatrix
public import P.FaltingsHeightBounds.ThetaTransformationFormula.DetIsEmptyOrNonempty
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HliftAlgHom
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LocalizationAway
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HconnMatrix
public import P.FaltingsHeightBounds.ThetaTransformationFormula.IdealEqTopIffOne
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExistsLeftInvSubtype
public import P.FaltingsHeightBounds.ThetaTransformationFormula.NormBoundDvd
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HTsubCHunit
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ZeroPowZeroNeOne
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExpSummable
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExpPosContinuous
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HMRename
public import P.FaltingsHeightBounds.ThetaTransformationFormula.KeyRename
public import P.FaltingsHeightBounds.ThetaTransformationFormula.PiFinsetIcc
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HliftExistsIntegralInjAlgHomOfFg
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MatrixCondition
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HuniqBasis
public import P.FaltingsHeightBounds.ThetaTransformationFormula.RangeNatDegree
public import P.FaltingsHeightBounds.ThetaTransformationFormula.IsPreconnectedOfForallPair
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MaxSiegel
public import P.FaltingsHeightBounds.ThetaTransformationFormula.InjectiveIdentityFrame
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MaxFactorial
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HmainMvPolynomial
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MvPolynomialInductionOn
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MatrixContinuous
public import P.FaltingsHeightBounds.ThetaTransformationFormula.OfRealRealEqIdEigenvectorBasis
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HcontMatrix
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HTsubCKey
public import P.FaltingsHeightBounds.ThetaTransformationFormula.EqTopIffSymplecticGroup
public import P.FaltingsHeightBounds.ThetaTransformationFormula.DvdOfMulRightDvdDvdOfMulLeftDvd
public import P.FaltingsHeightBounds.ThetaTransformationFormula.DetNegSmul
public import P.FaltingsHeightBounds.ThetaTransformationFormula.AddIdentity
public import P.FaltingsHeightBounds.ThetaTransformationFormula.UnfoldExp
public import P.FaltingsHeightBounds.ThetaTransformationFormula.CastOfReal
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LeRflLinearIndependentEmptyType
public import P.FaltingsHeightBounds.ThetaTransformationFormula.HshiftHconst
public import P.FaltingsHeightBounds.ThetaTransformationFormula.KeySymplecticGroup2
public import P.FaltingsHeightBounds.ThetaTransformationFormula.KeySymplecticGroup
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExpMatrix
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MatrixHasDerivAt
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LamBound
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HzeroSiegel
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameFrame
public import P.FaltingsHeightBounds.ThetaTransformationFormula.MulPowOneMul
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameWeightedHomogeneousComponent

@[expose] public section

namespace Arithmetic.AbelianHeights

open WeightedHomogeneousComponentHasSumTheory

theorem maxFactorialMatrixCondition : MatrixMvPolynomialCondition_12 :=
  maxFactorial_6 matrixCondition_56 expSummable_2

theorem arithmeticAbelianHeights_265 : MatrixMvPolynomialCondition_35 :=
  hmainMvPolynomial maxFactorialMatrixCondition

theorem localizationAwayInProof_11 : IsDomainFiniteTypeCondition_12 :=
  hliftAlgHom localizationAwayInProof_2
    (hliftExistsIntegralInjAlgHomOfFg (hrootsFiniteType rangeNatDegree_16))

theorem localizationAwayInProof_10 : IsDomainFiniteTypeCondition_5 :=
  hboundAdjoin localizationAwayInProof_11 existsLeftInvSubtype

theorem localizationAwayInProof_7 : IsDomainFiniteTypeCondition_13 :=
  hboundFractionRing localizationAwayInProof_11 idealEqTopIffOne

theorem lamBound_66 : MvPolynomialEvalDualCondition :=
  matrixHasDerivAt lamBound_45

theorem lamBound_65 : MatrixExpCondition :=
  expMatrix lamBound_66

theorem lamBound_47 : ExpContinuousOnCondition :=
  hconstMatrix lamBound_66 lamBound_65
    mvPolynomialInductionOn_8

theorem hconnMatrixMatrixContinuous : MatrixContinuousOnCondition_2 :=
  hconnMatrix mvPolynomialInductionOn_8 matrixContinuous
    isPreconnectedOfForallPair

theorem arithmeticAbelianHeights_232 : MatrixSiegelCondition_94 :=
  detNegSmul idealOfRealHom expPosContinuous

theorem addIdentity_473 (hA : MatrixSymplecticGroupCondition) : SymplecticGroupMatrixCondition_3 :=
  keySymplecticGroup_2 arithmeticAbelianHeights_232 unfoldExp
    castOfReal addIdentity_356 eqTopIffSymplecticGroup hA

theorem addIdentity_549 (hA : MatrixSymplecticGroupCondition) :
    SymplecticGroupToEmbeddingCondition_3 :=
  keySymplecticGroup arithmeticAbelianHeights_232 unfoldExp
    castOfReal addIdentity_356 eqTopIffSymplecticGroup hA

theorem addIdentityLamBound (hA : MatrixSymplecticGroupCondition) : SymplecticGroupMatrixCondition :=
  arithmeticAbelianHeights_189 (addIdentity_473 hA) lamBound_66
    lamBound_65 hA hzeroSiegel

theorem addIdentityLamBound_2 (hA : MatrixSymplecticGroupCondition) : SymplecticGroupToEmbeddingCondition_2 :=
  zeroPowZeroNeOne (addIdentity_549 hA) lamBound_66
    lamBound_65 hA hzeroSiegel

theorem hshiftHconstAddIdentity : MvPolynomialFrameCondition_3 :=
  frameWeightedHomogeneousComponent (hTsubCHunit
    (hshiftHconst arithmeticAbelianHeights_232 unfoldExp
      addIdentity_356)
    lamBound_66 lamBound_65 hzeroSiegel)

theorem lamBound_69 (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8) :
    MatrixSiegelCondition_118 :=
  normBoundDvd (addIdentityLamBound hA) hA hR maxFactorialMatrixCondition
    lamBound_65

theorem lamBoundLog (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8) :
    MvPolynomialFrameCondition_5 :=
  hTsubCKey (mulPowOneMul (addIdentityLamBound_2 hA))
    (frameFrame_2 lamBound_47 mvPolynomialInductionOn_8) hA
    detIsEmptyOrNonempty hR hcontMatrix logInProof_101
    (maxSiegel lamBound_45 lamBound_65
      maxFactorialMatrixCondition)

theorem arithmeticAbelianHeights_230 (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8) :
    MvPolynomialFrameCondition :=
  injectiveIdentityFrame basisMonomialsFrame piFinsetIcc_6
    (lamBoundLog hA hR)

theorem keyRename (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8) :
    MvPolynomialAevalCondition_12 :=
  leRflLinearIndependentEmptyType (hMRename basisMonomialsFrame
    piFinsetIcc_6 (keyRename_3 (lamBoundLog hA hR)))

theorem lamBoundLocalizationAway (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8)
    (hI : MvPolynomialFrameCondition_2) : WeightedHomogeneousComponentHasSumTheory.FramePolynomialCondition_2 :=
  lcmLcmPos_4 (lamBound_69 hA hR) hI localizationAwayInProof_10
    hshiftHconstAddIdentity (huniqBasis basisMonomialsFrame) matrixContinuous
    lamBound_47 mvPolynomialInductionOn_8

theorem lamBound_59 (hA : MatrixSymplecticGroupCondition) (hR : MatrixSiegelCondition_8)
    (hI : MvPolynomialFrameCondition_2) : EmptyElimCondition :=
  dvdOfMulRightDvdDvdOfMulLeftDvd (lamBoundLocalizationAway hA hR hI) hshiftHconstAddIdentity
    matrixContinuous lamBound_47 mvPolynomialInductionOn_8
    hconnMatrixMatrixContinuous

end Arithmetic.AbelianHeights
