import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Height gap on `P^1` with a polynomial dependence on the degree of the field: for an endomorphism `f` of `P^1`
of degree `de ≥ 2` over a number field `K`, every point of `P^1(K)` that is not preperiodic has canonical height
at least `size f / de^M`, `M = T_4((16 de)^300) · [K:ℚ]^1080`, where `size f = [K:ℚ] + inf over u ∈ GL_2(K)` of
the height of the coefficients of `u ∘ f ∘ u⁻¹` (heights are Mathlib's `Height.logHeight`, relative to `K`).
Here an endomorphism of `P^1` over `K` of degree `de` is a pair `(F, G)` of binary forms of degree `de` with
no common nontrivial zero over an algebraic closure of `K`; `T_0(x) = x`, `T_{i+1}(x) = 2^{T_i(x)}`.
Proved in the source as `ProjectiveLineBounds.heightGapPolyBound` (project 01). -/

namespace HeightGapProjectiveLine

section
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

end

def IsPreperiodicPt {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineEndomorphism K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.arithmeticActionImpl^[n] (homogeneousCoords x) = c • f.arithmeticActionImpl^[m] (homogeneousCoords x)

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def HeightGapPolyBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (x : Option K),
    ¬ IsPreperiodicPt f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ canonicalHeight f x

def Statement : Prop := HeightGapPolyBound

end HeightGapProjectiveLine
