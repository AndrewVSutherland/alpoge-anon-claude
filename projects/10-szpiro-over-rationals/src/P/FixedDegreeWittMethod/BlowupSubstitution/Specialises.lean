module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.ArithmeticCondition_3 MvPolynomial

def specialiseImpl {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure SpecialisesImpl {γ Φ B : Type} {s : ℕ} (𝓖 : ModelInProof γ s Φ B) (c : γ → ℤ) (𝓜 : ModelInProof Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.primrecGtUnpair_2 = 𝓜.primrecGtUnpair_2
  poly : specialiseImpl c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (specialiseImpl c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (specialiseImpl c) = 𝓜.el f ∧
    (𝓖.mp f).map (specialiseImpl c) = 𝓜.mp f) ∧ ∀ β, specialiseImpl c (𝓖.P β) = 𝓜.P β
def ModelEmptyCondition : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : ModelInProof γ s Φ B) (c : γ → ℤ) (𝓜 : ModelInProof Empty s Φ B), SpecialisesImpl 𝓖 c 𝓜 →
  (𝓜.ValuationConditionConjCondition Empty.elim → 𝓖.ValuationConditionConjCondition c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), polynomialAlgebraicNumbers c t 𝓖.dl = polynomialAlgebraicNumbers Empty.elim t 𝓜.dl ∧
    𝓖.W.map (polynomialAlgebraicNumbers c t) = 𝓜.W.map (polynomialAlgebraicNumbers Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (polynomialAlgebraicNumbers c t) = (𝓜.mp f).map (polynomialAlgebraicNumbers Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev ArithmeticHyperbolicCarrier (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def ModelEmptyCondition_2 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (ModelInProof (ArithmeticHyperbolicCarrier Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, CardBoundedDegreeCondition ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : ModelInProof Empty s Φ B), ArithmeticSubmoduleMatrixCondition_8 X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, SpecialisesImpl 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def ArithmeticSubmoduleMatrixCondition_30 : Prop := ModelEmptyCondition → ModelEmptyCondition_2 → FinrankBoundCondition_5

end Arithmetic.WittVectorMethod.NumberFieldSide
