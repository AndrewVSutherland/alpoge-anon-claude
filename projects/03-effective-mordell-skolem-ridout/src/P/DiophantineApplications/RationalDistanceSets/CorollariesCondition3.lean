module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition4

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Polynomial Corollaries.Curves

def CharZeroSquarefreeCondition_4 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → IsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K

def CharZeroSquarefreeCondition_3 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      RelIndexCondition k t y⁻¹ ∧ RelIndexCondition k t (t * y⁻¹)

def CharZeroSquarefreeCondition_5 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → IsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ 2 ≤ functionFieldGenus k K

def CorollariesCondition_409 : Prop :=
  CharZeroTranscendentalCondition → CharZeroLinearIndependentCondition → CharZeroSquarefreeCondition_4 → CharZeroSquarefreeCondition_3 → CharZeroSquarefreeCondition_5

def CorollariesCondition_46 : Prop :=
  IsOpenImmersionIsIntegralCondition → CharZeroSquarefreeCondition_5 → ∀ G : ℕ → ℕ, NumberFieldGenusCondition G → NatDegreeSquarefreeCondition (G 7)

end Corollaries.RationalDistanceSets
