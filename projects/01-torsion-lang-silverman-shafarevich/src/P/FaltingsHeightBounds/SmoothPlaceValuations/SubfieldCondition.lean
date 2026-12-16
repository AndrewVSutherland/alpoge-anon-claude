module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition
open Dual

def SubfieldCondition_4 : Prop := ∀ (s : FieldPointAbsoluteValueStrictData) (L : Subfield AlgebraicClosureCarrier) (π : AlgebraicClosureCarrier) (C : Finset AlgebraicClosureCarrier), CharZeroCondition_2 s s.v L π →
  ∃ (L' : Subfield AlgebraicClosureCarrier) (π' : AlgebraicClosureCarrier), L ≤ L' ∧ (C : Set AlgebraicClosureCarrier) ⊆ L' ∧ CharZeroCondition_2 s s.v L' π'

def SubfieldCondition_5 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → BijectiveOfRealCondition AlgebraicClosureCarrier f →
    ∃ ψ ∈ K, natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ f

end Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition
