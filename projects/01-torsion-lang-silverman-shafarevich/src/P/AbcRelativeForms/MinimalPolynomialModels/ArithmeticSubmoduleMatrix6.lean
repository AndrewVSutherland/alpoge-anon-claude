module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Tower

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def arithmeticSubmoduleMatrix_54 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def framesInProof_6 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_54 3 b
def framesInProof_2 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_54 8 b
def arithmeticSubmoduleMatrix_27 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_54 60 b
def arithmeticSubmoduleMatrix_49 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_54 4 b

def rangeInfinitePlace (zilberPinkHeightsIdentity : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (zilberPinkHeightsIdentity (infinitePlaceInProof_3 i) + arithmeticSubmoduleMatrix_27 i + arithmeticSubmoduleMatrix_49 i + towerInProof_5 i + 100 * (i + 1) ^ 5)

def arithmeticSubmoduleMatrix_71 (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_49 (rangeInfinitePlace zilberPinkHeightsIdentity) (fun b m => 2 * Arithmetic.WittVectorMethod.ArithmeticCondition_3.finrankBoundSize infinitePlaceInProof_3 finrankBound_3 b m) d n

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
