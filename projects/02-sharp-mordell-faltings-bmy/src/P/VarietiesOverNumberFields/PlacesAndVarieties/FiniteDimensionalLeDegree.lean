module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.BoundCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Foldr
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ResidualByPow
public import P.VarietiesOverNumberFields.PlacesAndVarieties.DerivationAdicCompletion
public import P.VarietiesOverNumberFields.PlacesAndVarieties.CodRestrictToSubring
public import P.VarietiesOverNumberFields.PlacesAndVarieties.MaximalIdealIdeal
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ZModElim
public import P.VarietiesOverNumberFields.PlacesAndVarieties.HOScheme
public import P.VarietiesOverNumberFields.PlacesAndVarieties.RangeFromSpec
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ConstantsToAlgebra
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IsAffineOpenGermToFunctionField
public import P.VarietiesOverNumberFields.PlacesAndVarieties.AdjoinRange
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SmoothOfRelativeDimensionExistsIs
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SmoothExistsIsStandardSmoothOf
public import P.VarietiesOverNumberFields.PlacesAndVarieties.UnfoldIntermediateField
public import P.VarietiesOverNumberFields.PlacesAndVarieties.RegAt
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LangCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.HcardFinrank
public import P.VarietiesOverNumberFields.PlacesAndVarieties.LangCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SqrtBoundIndep
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.ValuationConditionLe
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.PointsAndPresheafStalks
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition2
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dim
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.Indep
public import P.VarietiesOverNumberFields.PlacesAndVarieties.LiftCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.OfFiniteIsAlgebraic
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ValuationSubringValuation
public import P.VarietiesOverNumberFields.PlacesAndVarieties.FiniteDimensionalIntermediateField2
public import P.VarietiesOverNumberFields.PlacesAndVarieties.HprimHcoord
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IsAlgebraicIsAlgebraicDef
public import P.VarietiesOverNumberFields.PlacesAndVarieties.AdjoinInductionMem
public import P.VarietiesOverNumberFields.PlacesAndVarieties.BasicOpenExistsBasicOpenLe
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SwapAbsurd
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ValueHN
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SupportIdentity
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceProdPos
public import P.VarietiesOverNumberFields.PlacesAndVarieties.FormHeight
public import P.VarietiesOverNumberFields.LocalHeightSums.Arithmetic

@[expose] public section

namespace Arithmetic.CompleteVarieties

theorem finiteDimensionalLeDegree : BoundCondition where
  weakInProof_7 := tupleSort
  weakInProof_12 := trivSqZeroExtResidualByPow
  weakInProof_10 := adicCompletionInProof
  weakInProof_11 := codRestrictToSubring
  weakInProof_6 := maximalIdealIdeal
  localFrame := hflatHassoc
  centre := hOScheme
  addSubgroupInProof_8 := rangeFromSpec
  valueIdentity := constantsToAlgebra
  weakInProof_4 := isAffineOpenGermToFunctionField
  arithmeticCondition_21 := adjoinRange_2
  parameters := smoothOfRelativeDimensionExistsIs_2
  rank := smoothExistsIsStandardSmoothOf
  arithmeticCondition_54 := unfoldIntermediateField_2
  arithmeticCondition_42 := regAt_5
  maximalIdealEqLog := normIdentityNormNonneg
  langCondition_8 := langCondition_13
  infinitePlaceMult := hcardFinrank
  langCondition_19 := langCondition_20
  weakInProof_8 := sqrtBoundIndep
  weakInProof_9 := valuationConditionLe
  genericPoint := liftCondition_92
  liftCondition_128 := liftCondition_112
  dualBasis := dimInProof_8
  weakInProof_13 := hGGHsize
  errGt := liftCondition_48
  weakInProof_5 := ofFiniteIsAlgebraic
  weakInProof_3 := valuationSubringValuation_2
  arithmeticCondition_33 := finiteDimensionalIntermediateField
  atlas := hprimHcoord
  arithmeticCondition_29 := isAlgebraicIsAlgebraicDef
  arithmeticInProof_102 := adjoinInductionMem
  weakInProof := basicOpenExistsBasicOpenLe
  arithmeticInProof_95 := swapAbsurd
  arithmeticCondition_40 := valueHN
  weakInProof_2 := supportIdentity_8
  placesOver := placeProdPos
  arithmeticCondition_37 := formHeightInProof_3
  adjoinRange_6 := arithmeticInProof_155

end Arithmetic.CompleteVarieties
