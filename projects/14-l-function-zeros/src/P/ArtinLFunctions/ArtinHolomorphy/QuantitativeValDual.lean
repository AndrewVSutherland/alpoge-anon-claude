module
public import P.ArtinLFunctions.ArtinHolomorphy.ValDual
public import P.GaloisGaussianGeometry.BaseGeometryExistence.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ResolveLeft

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem quantitativeInProof_29 : EvalDistinctExpSymCondition.NumberFieldIsGaloisCondition_14 := fun L _ _ _ δ hValueNonneg hδ =>
  weightedPrimeSumBound_of_truncated (primeConditionPrimeDiscr L) hValueNonneg hδ.le
    (Field.QuantitativeImpl.lamQuantitativeMaxLt L (Field.QuantitativeImpl.arithDegree Field.QuantitativeImpl.galoisPrimeEstimateInputs L) δ hValueNonneg hδ)

theorem resolveLeftQuantitative : NeZeroDirichletCharacterCondition_2 :=
  EvalDistinctExpSymCondition.resolveLeft quantitativeInProof_29 valDual

theorem quantitativeValDual : NeZeroDirichletCharacterCondition :=
  EvalDistinctExpSymCondition.resolveLeft_3 quantitativeInProof_29 valDual

end ZeroFreeHalfPlane
