import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open MvPolynomial

structure ProjectiveLineEndomorphism (K : Type) [Field K] (de : ℕ) where
  F : MvPolynomial (Fin 2) K
  G : MvPolynomial (Fin 2) K
  isHomogeneous_F : F.IsHomogeneous de
  isHomogeneous_G : G.IsHomogeneous de
  no_common_zero : ∀ v : Fin 2 → AlgebraicClosure K, v ≠ 0 →
    MvPolynomial.aeval v F ≠ 0 ∨ MvPolynomial.aeval v G ≠ 0

variable {K : Type} [Field K] {de : ℕ}

noncomputable def ProjectiveLineEndomorphism.arithmeticActionImpl (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K) : Fin 2 → K :=
  ![MvPolynomial.eval v f.F, MvPolynomial.eval v f.G]

def homogeneousCoords : Option K → Fin 2 → K
  | some a => ![a, 1]
  | none => ![1, 0]

noncomputable def linearForm (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  ∑ j, C (M i j) * X j

noncomputable def conjugateForms (u : GL (Fin 2) K) (F G : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  C ((u : Matrix (Fin 2) (Fin 2) K) i 0) *
      bind₁ (linearForm ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) F +
    C ((u : Matrix (Fin 2) (Fin 2) K) i 1) *
      bind₁ (linearForm ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) G

noncomputable def formCoeffs (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) :
    Fin 2 × Fin (de + 1) → K :=
  fun p => (P p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (de - (p.2 : ℕ)))

section NumberField

variable [NumberField K]

noncomputable def formsHeight (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) : ℝ :=
  Height.logHeight (formCoeffs de P)

noncomputable def canonicalHeight (f : ProjectiveLineEndomorphism K de) (x : Option K) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Height.logHeight (f.arithmeticActionImpl^[n] (homogeneousCoords x)) / (de : ℝ) ^ n)

noncomputable def size (f : ProjectiveLineEndomorphism K de) : ℝ :=
  (Module.finrank ℚ K : ℝ) + ⨅ u : GL (Fin 2) K, formsHeight de (conjugateForms u f.F f.G)

end NumberField

def ContainsSpecialLinearImpl (de : ℕ) : Prop :=
  ∃ B C η : ℝ, 0 < B ∧ 0 < C ∧ 0 < η ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de),
      (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, canonicalHeight f x ≤ η * size f) →
      size f ≤ C * (Module.finrank ℚ K : ℝ) *
        (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)|)

def ContainsSpecialLinearNumberField (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinearImpl de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
        (∀ x ∈ T, canonicalHeight f x ≤
            size f / ((c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ))) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end ProjectiveLineDynamics
