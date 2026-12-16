module
public import P.FixedDegreeWittMethod.BlowupSubstitution.LiftCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def factorialInProof_105 (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def factorialInProof_31 (d : ℕ) : ℕ := (factorialInProof_105 d + 1) ^ d

def factorialInProof_170 (d : ℕ) : ℕ := 2 * (d + 2 * factorialInProof_105 d + 2 * d + d * d + 1 + 3 * factorialInProof_31 d)

def infinitePlaceInProof_3 (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * factorialInProof_170 b + factorialInProof_31 b) + factorialInProof_170 b + factorialInProof_31 b + 2 * b

def towerImpl : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ towerImpl k

def towerInProof_5 (b : ℕ) : ℕ := towerImpl (b + 16)

def framesPlaceInjectiveAeval (zilberPinkHeightsIdentity : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (zilberPinkHeightsIdentity (infinitePlaceInProof_3 i) + towerInProof_5 i + 100 * (i + 1) ^ 5)

def finrankBound_100 (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => finrankBound_3 (G b) (2 * finrankBound_100 G finrankBound_3 s (G^[4] b)) + 4 * finrankBound_100 G finrankBound_3 s (G^[4] b) + 2 * G (G b)

def finrankBound_49 (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := finrankBound_100 G finrankBound_3 d (d + 2 * n + 5)

def finrankBoundArithmetic (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_49 (framesPlaceInjectiveAeval zilberPinkHeightsIdentity) (fun b m => 2 * Arithmetic.WittVectorMethod.ArithmeticCondition_3.finrankBoundSize infinitePlaceInProof_3 finrankBound_3 b m) d n

open Arithmetic.WittVectorMethod.NumberFieldSide in
def FinrankBoundMonotoneCondition_2 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArithmeticSubmoduleMatrixCondition_2 G → NumberFieldFinrankCondition_28 G → NumberFieldLmulCharpolyCondition_2 G → NumberFieldLmulCharpolyCondition_3 G → MvPolynomialCardCondition_4 d G finrankBound_3 → NumberFieldIsGaloisCondition_2 → NumberFieldIsPrimitiveRootCondition →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_49 G finrankBound_3 d n)

def HermiteCondition (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
