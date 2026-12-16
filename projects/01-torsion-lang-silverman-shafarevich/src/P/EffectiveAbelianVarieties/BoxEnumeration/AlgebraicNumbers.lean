import Mathlib

namespace PartrecGetDTheory

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra AlgebraicNumbers F]

def valuationSubringInProof := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers F a) = 1}

def GenusImpl (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : valuationSubringInProof F →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeightImpl (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc AlgebraicNumbers, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers F) (x y : F) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ GenusImpl F g

noncomputable def matrixEqAeval {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def RelativeInequalityAt (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def idealMembership {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def ValuationConditionConjCondition (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * idealMembership x + c

def MatrixDerivationCondition (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def ValuationCondition [Primcodable AlgebraicNumbers] : Prop := (Computable₂ fun a b : AlgebraicNumbers => a + b) ∧ Computable₂ fun a b : AlgebraicNumbers => a * b

def PartrecComputableCondition : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, HasLargeHeightImpl (map (Int.castRingHom AlgebraicNumbers) (matrixEqAeval g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, RelativeInequalityAt n c →
      ∀ x y : ℚ, aeval ![x, y] (matrixEqAeval g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def SubNilIsEmptyNilCases : Prop :=
  ∀ [Primcodable AlgebraicNumbers], ValuationCondition → ∃ (E : List (List AlgebraicNumbers) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, HasLargeHeightImpl (matrixEqAeval l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers),
      e ≤ n → MatrixDerivationCondition n K → ValuationConditionConjCondition K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (matrixEqAeval l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def ComputableRelativeInequalityAt : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → RelativeInequalityAt n (C n)

def ExplicitBoundsImpl : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], MatrixDerivationCondition n K → ValuationConditionConjCondition K n (C n)

def PartrecHasLargeHeightCondition : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, HasLargeHeightImpl (map (Int.castRingHom AlgebraicNumbers) (matrixEqAeval g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (matrixEqAeval g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def GroundBasisCondition : Prop :=
  ∀ [Primcodable AlgebraicNumbers], ValuationCondition → ∃ A : AlgebraicNumbers × List (List AlgebraicNumbers) →. List (AlgebraicNumbers × AlgebraicNumbers), Partrec A ∧
    ∀ α l, HasLargeHeightImpl (matrixEqAeval l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (matrixEqAeval l) = 0

def CMFieldPropertiesRangeSumCondition : Prop :=
  (∃ _ : Primcodable AlgebraicNumbers, ValuationCondition) ∧ PartrecComputableCondition ∧ SubNilIsEmptyNilCases ∧ (ComputableRelativeInequalityAt → PartrecHasLargeHeightCondition) ∧ (ExplicitBoundsImpl → GroundBasisCondition)

end PartrecGetDTheory
