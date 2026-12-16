module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DirichletCharacterConductorEq
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimitiveCharacterEqZero
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DirichletCharacterLFunctionTrivEq

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

theorem hzPrimitiveCharacter (hH : NeZeroDirichletCharacterCondition_2) (nhdsInProof : RiemannHypothesis) :
    NeZeroDirichletCharacterCondition := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    primitiveCharacterEqZero χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have honeImpl : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [honeImpl] at hz'
    exact dirichletCharacterLFunctionTrivEq nhdsInProof χ.conductor h0 h1 hz'
  · exact dirichletCharacterConductorEq hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
