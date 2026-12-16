module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ResolveLeft2
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.HzPrimitiveCharacter

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

theorem resolveLeft_3 (hB : NumberFieldIsGaloisCondition_14) (nhdsInProof : RiemannHypothesis) :
    NeZeroDirichletCharacterCondition :=
  hzPrimitiveCharacter (resolveLeft hB nhdsInProof) nhdsInProof

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
