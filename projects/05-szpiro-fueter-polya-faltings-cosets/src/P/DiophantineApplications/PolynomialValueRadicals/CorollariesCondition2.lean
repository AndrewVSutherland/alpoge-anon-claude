module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace Corollaries

open AbcStatement

inductive SuccDefinableCases : ℕ → Type
  | succ : SuccDefinableCases 1

inductive CoprimeDefinableCases : ℕ → Type
  | coprime : CoprimeDefinableCases 2

def firstOrderLanguage : FirstOrder.Language where
  Functions := SuccDefinableCases
  Relations := CoprimeDefinableCases

instance instStructure : firstOrderLanguage.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, SuccDefinableCases.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, CoprimeDefinableCases.coprime, v => Nat.Coprime (v 0) (v 1)

def DefinableCondition : Prop :=
  (∅ : Set ℕ).Definable firstOrderLanguage {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable firstOrderLanguage {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def NaturalRadicalDefinableCondition : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical (x + i) = naturalRadical (y + i)) → x = y) →
    DefinableCondition

def FactorialProdCondition : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def CorollariesCondition_453 : Prop := CastRingHomSeparableCondition_7 → FactorialProdCondition

end Corollaries
