module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.NeZeroDirichletCharacterCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.LFunctionNeZero
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DirichletCharacterLFunctionTrivEq

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

theorem resolveLeft (hB : NumberFieldIsGaloisCondition_14) (nhdsInProof : RiemannHypothesis) :
    NeZeroDirichletCharacterCondition_2 := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact dirichletCharacterNeZero nhdsInProof N hs (h.resolve_left fun h' => h' rfl)
  · exact lFunctionNeZero hB hχ hs

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
