module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.AevalMvPolynomial
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ZeroMem
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ExtendSchemeIdentityMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Constants
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.InjectiveInjective
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Approx
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.UnfoldDenseMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.AlgebraMapOfSubfieldIsSplittingField
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ExistsLift
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.AlgebraMapRingHomMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.InrInlValuationMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.BasisSepMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ExistsLift2
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HcommToAlgebraMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HbaseAlgebraMapMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.KeyFunctionFieldMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.IntegralBasisAlgebraMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.IntermediateField
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HcAlgebraMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HrootsIsIntegralMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.FixedPointsMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HzAlgebraicIndependent
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ExtendTIdentityMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.BoundedDegree
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.DualContractionCoordinateCompare
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.SmallAlgebraMapMap
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Submodule
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.HformFunctionFieldMap

@[expose] public section

namespace Arithmetic.AbelianHeights.RelativeForm

theorem filterInProof_2 : BirationalData where
  uniformPoints_46 := symIdentitySubtype
  valuationCondition_16 := valuationCondition_34
  valuationCondition_13 := extendSchemeIdentityMap
  expansionInProof := existsIsTranscendenceBasisSuperset
  exchange := injectiveInjective_3
  decomposition := approxInProof
  inertia := unfoldDenseMap
  subgroupInProof_40 := minpolyProdNeZeroIffMap
  derivationCondition_7 := derivationCondition_13
  hMap_139 := algebraMapRingHomMap
  hMap_133 := inrInlValuationMap
  hMap_109 := basisSepMap
  dualInProof_4 := injInfinitePlace
  elimInProof_77 := hcommToAlgebraMap
  invariant := hbaseAlgebraMapMap
  hMap_155 := keyFunctionFieldMap
  fieldsInProof_3 := integralBasisAlgebraMap
  hMap_173 := hbaseSimpleMap
  fieldsInProof_4 := hcAlgebraMap_2
  hMap_146 := hrootsIsIntegralMap
  hMap_143 := fixedPointsMap
  fieldsInProof := hzAlgebraicIndependent
  denInProof_2 := extendTIdentityMap
  fieldsInProof_2 := hDrestrictMulNeZero
  tangent := tangentInProof_2
  algebraicIndependentGtIdeal := dualContractionCoordinateCompare
  factorialInProof_11 := smallAlgebraMapMap
  logFinrank_5 := hstabCastNeZeroMap
  hMap_205 := hformFunctionFieldMap

theorem filterInProof_43 (k : DualDualConditionExpansionData) : SubmonoidConditionCondition_4 := filterInProof_2.isOpenMemTarget k

end Arithmetic.AbelianHeights.RelativeForm
