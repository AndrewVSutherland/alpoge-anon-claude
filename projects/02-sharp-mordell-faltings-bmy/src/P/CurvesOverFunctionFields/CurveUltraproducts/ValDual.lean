import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves

theorem valDual (h1 : LiftCountCondition_4) (h2 : TowerConditionTowerCondition) (h3 : FamQuantitativeCondition_2) (h4 : MatrixConditionFramesCondition_2) (h5 : MatrixConditionFramesCondition) (h6Impl : GroundLiftCondition)
    (h7 : MatrixConditionIndepCondition) (h8Impl : ArithmeticConditionCondition_23) (h9Impl : MatrixConditionIndepCondition_3) (h10Impl : MatrixConditionIndepCondition_2) (h11Impl : GroundAvoidsCentersCondition) (h12 : GroundValConditionCondition) (h13 : ModelConditionCondition_11)
    (depCondition_6 : ValIsCMConditionCondition) (depInProof_131 : IsCMConditionCardConditionCondition) (expInProof_148 : PlaceConditionCondition) (depInProof_132 : ArithmeticCondition_276) (memComplSingletonIff_4 : FamIndepCondition) :
    CardInjectiveSupportMonomialPrimes → NodalReduction.FramePlaceCondition → Val.ModelCondition → ModelCondition := fun c d v =>
  have deriv' : DerivationFamCondition := h1 c
  have hFramesEqDeriv : FramesImpl := h2 c deriv'
  have indep' : Indep := h3 c deriv' hFramesEqDeriv
  have hDerivInProof_8 : PlaceValuationIdentityCondition_17 := h4 c
  have hMatrixConditionEqH5 : MatrixCondition_6 := h5
  have dimensionInProof_72 : DegSubSummableDegData := h6Impl c hFramesEqDeriv indep' hDerivInProof_8 hMatrixConditionEqH5
  have hDimensionIdentity_15 : PlaceValuationIdentityCondition_15 := h7 c hDerivInProof_8 dimensionInProof_72
  have dimensionInProof_8 : primeAlgebraicNumbers := h8Impl c hDerivInProof_8 hDimensionIdentity_15
  have hDerivInProof_9 : PadicAlgClCondition_2 := h9Impl c d
  have canon' : BaseBaseIsAlgebraicYData := h10Impl c deriv' hMatrixConditionEqH5 hDerivInProof_9
  have dim' : IdealIsPrimeCondition := h11Impl c
  have coverInProof_3 : SubgroupCoreConditionCondition := h12 c indep' canon' dim'
  have hCanonIdentity : SubalgebraCoeffConditionCondition_3 := h13 c canon'
  have hDerivInProof_11 : PlaceSumIdentityCondition := depCondition_6 c
  have hCardEqBy_78 : IsCMCondition := depInProof_131 v.valuationInProof_15 v.traceForm coverInProof_3 hCanonIdentity hDerivInProof_11
  have product' : UniformBoundsAlgebraicNumbers := expInProof_148
  have exists' : Exists := depInProof_132 c product'
  have existsToAlgebraIsAlgebraic : SpaceAnalyticAtCondition := memComplSingletonIff_4 c
  ⟨deriv', hFramesEqDeriv, dimensionInProof_72, dimensionInProof_8, canon', dim', coverInProof_3, hCanonIdentity, hDerivInProof_11, hCardEqBy_78, exists', existsToAlgebraIsAlgebraic⟩

end Arithmetic.Parshin.UnivFilterCondition
