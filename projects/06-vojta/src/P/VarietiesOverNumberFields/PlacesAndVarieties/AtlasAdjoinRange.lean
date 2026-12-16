import P.VarietiesOverNumberFields.PlacesAndVarieties.HprimHcoord
import P.VarietiesOverNumberFields.PlacesAndVarieties.IsAlgebraicIsAlgebraicDef
import P.VarietiesOverNumberFields.PlacesAndVarieties.Foldr
import P.VarietiesOverNumberFields.PlacesAndVarieties.RegAt
import P.VarietiesOverNumberFields.PlacesAndVarieties.HOScheme
import P.VarietiesOverNumberFields.PlacesAndVarieties.IsAffineOpenGermToFunctionField
import P.VarietiesOverNumberFields.PlacesAndVarieties.SmoothOfRelativeDimensionExistsIs
import P.VarietiesOverNumberFields.PlacesAndVarieties.DerivationAdicCompletion
import P.VarietiesOverNumberFields.PlacesAndVarieties.AdjoinRange
import P.VarietiesOverNumberFields.PlacesAndVarieties.ConstantsToAlgebra
import P.VarietiesOverNumberFields.PlacesAndVarieties.UnfoldIntermediateField
import P.VarietiesOverNumberFields.PlacesAndVarieties.Dim
import P.VarietiesOverNumberFields.PlacesAndVarieties.SmoothExistsIsStandardSmoothOf
import P.VarietiesOverNumberFields.PlacesAndVarieties.ZModElim
import P.VarietiesOverNumberFields.PlacesAndVarieties.MaximalIdealIdeal
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
import P.VarietiesOverNumberFields.PlacesAndVarieties.FormHeight
import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceProdPos
import P.VarietiesOverNumberFields.PlacesAndVarieties.OfFiniteIsAlgebraic
import P.VarietiesOverNumberFields.PlacesAndVarieties.FiniteDimensionalIntermediateField2
import P.VarietiesOverNumberFields.PlacesAndVarieties.AdjoinInductionMem
import P.VarietiesOverNumberFields.PlacesAndVarieties.BasicOpenExistsBasicOpenLe
import P.VarietiesOverNumberFields.LocalHeightSums.Arithmetic
import P.VarietiesOverNumberFields.PlacesAndVarieties.ResidualByPow
import P.VarietiesOverNumberFields.PlacesAndVarieties.RangeFromSpec
import P.VarietiesOverNumberFields.PlacesAndVarieties.ValuationSubringValuation
import P.VarietiesOverNumberFields.PlacesAndVarieties.SupportIdentity
import P.VarietiesOverNumberFields.PlacesAndVarieties.CodRestrictToSubring
import P.VarietiesOverNumberFields.PlacesAndVarieties.ValueHN
import P.VarietiesOverNumberFields.PlacesAndVarieties.SwapAbsurd
import P.DiophantineApplications.CrossRatioHeights.IsIntegralIsIntegral
import P.ArithmeticVariants.SharpInequalityAssembly.HcardAeval
import P.AbcRelativeForms.PlaceDeformations.HrowsMatrix
import P.VarietiesOverNumberFields.KaehlerDifferentials.FiniteOfRankEqNatFinrank
import P.VarietiesOverNumberFields.KaehlerDifferentials.ExteriorPowerAlternatingMapLinear
import P.VarietiesOverNumberFields.KaehlerDifferentials.ExistsPrimitiveElementOneNeZero
import P.VarietiesOverNumberFields.KaehlerDifferentials.MatrixDet
import P.EffectiveVojtaInequality.UltrafilterFrames.FinitePlace
import P.EffectiveVojtaInequality.UltrafilterFrames.FactorBracket
import P.VarietiesOverNumberFields.PlacesAndVarieties.HlengthErrErrConditionAdjoinRange
import P.EffectiveVojtaInequality.UltrafilterFrames.FinitePlaceUniv

namespace Arithmetic.V.SharpForm
open Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.Variants Arithmetic.Variants.Toolkit

theorem boundedParameters : BoundedParametersOneExtensionData :=
  have s := UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17
  { arithmeticInProof_17 := arithmeticInProof_17
    bounded := boundedDegree_2
    parameters := locInProof_2.parameters
    maximalIdealEqLog := UltrafilterLogDerivatives.mvPolynomialMatrix.finitePlace_2
    mvPolynomialIffEval := One.hrowsMatrix
    minpoly := EffectiveLogDerivatives.mvPolynomialMatrix.isIntegralIsIntegral
    infinitePlaceMult := CharZeroCondition.finitePlaceUniv
    quot := s.height
    tangent := Toolkit.PrimeCharPCondition.hcardAeval_2
    root := s.root }

open Arithmetic.CompleteVarieties

theorem basisAdjoinRange : DualErrConditionExtensionData :=
  have basis := adjoinRange_2 rangeFromSpec
  { maximalIdealEqLog := normIdentityNormNonneg
    dual := dimInProof_8 smoothExistsIsStandardSmoothOf finiteOfRankEqNatFinrank DerivationCharZeroTheory.mvPolynomialAeval
    errCondition := fun h => h hOScheme smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear
      (regAt_5 isAffineOpenGermToFunctionField basis matrixDet_11)
      (unfoldIntermediateField_2 (hflatHassoc tupleSort trivSqZeroExtResidualByPow adicCompletionInProof
        codRestrictToSubring maximalIdealIdeal) isAffineOpenGermToFunctionField basis smoothOfRelativeDimensionExistsIs_2
        smoothExistsIsStandardSmoothOf matrixDet_11) }

theorem atlasAdjoinRange (h : ArithmeticCondition_137) : NumberFieldClosedsCondition ∧ NumberFieldClosedsCondition_3 ∧ NumberFieldClosedsCondition_2 := by
  have atlas := hprimHcoord existsPrimitiveElementOneNeZero constantsToAlgebra rangeFromSpec
    (adjoinRange_2 rangeFromSpec)
  have poly := adjoinInductionMem normIdentityNormNonneg
  have of := formHeightInProof_3 normIdentityNormNonneg atlas
    (isAlgebraicIsAlgebraicDef (finiteDimensionalIntermediateField ofFiniteIsAlgebraic valuationSubringValuation_2) atlas basisAdjoinRange.dual
      hOScheme) basisAdjoinRange.dual smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear poly
    (swapAbsurd normIdentityNormNonneg poly basicOpenExistsBasicOpenLe) supportIdentity_8 _ h.2
  have pr := arithmeticInProof_155 normIdentityNormNonneg (valueHN normIdentityNormNonneg) supportIdentity_8
    (placeProdPos normIdentityNormNonneg)
  have elimInProof_3 := (of _).1 h.1
  exact ⟨elimInProof_3, pr.1 elimInProof_3⟩

end Arithmetic.V.SharpForm
