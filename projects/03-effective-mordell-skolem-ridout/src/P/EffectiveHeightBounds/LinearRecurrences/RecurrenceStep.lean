module
public import P.EffectiveHeightBounds.LinearRecurrences.PositivityFiniteWith

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def initNatAbs (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def ComputableInitCondition : Prop :=
  ComputableComputableCondition_5 → ∀ C : ℕ × ℕ → ℕ, Computable C → ComputableCondition_8 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def ComputablePositivityFiniteWith : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → PositivityFiniteWith N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Subspace
