import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Preperiodic points on `P^1` with a polynomial dependence on the degree of the field: an endomorphism `f` of
`P^1` of degree `de ≥ 2` over a number field `K` has at most `T_4((16 de)^300) · [K:ℚ]^1080` preperiodic points
in `P^1(K)`.
Here an endomorphism of `P^1` over `K` of degree `de` is a pair `(F, G)` of binary forms of degree `de` with
no common nontrivial zero over an algebraic closure of `K`; `T_0(x) = x`, `T_{i+1}(x) = 2^{T_i(x)}`.
Proved in the source as `ProjectiveLineBounds.preperiodicPolyBound` (project 01). -/

namespace PreperiodicPointsProjectiveLine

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

end

def IsPreperiodicPt {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineEndomorphism K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.arithmeticActionImpl^[n] (homogeneousCoords x) = c • f.arithmeticActionImpl^[m] (homogeneousCoords x)

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def PreperiodicPolyBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
    (∀ x ∈ T, IsPreperiodicPt f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def Statement : Prop := PreperiodicPolyBound

end PreperiodicPointsProjectiveLine
