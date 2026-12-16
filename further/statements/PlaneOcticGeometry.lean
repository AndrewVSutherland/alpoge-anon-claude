import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Geometry of the plane octic {Σ uᵢ = 0, planeOctic u = 0} in ℙ³: over an algebraically closed field of
characteristic 0 it is parametrized by the affine curve y² = x³ + x + 2 via `octicParam`, together with the multiples
of (1, 1, −2, 0); the parametrization is birational (for some nonzero d ∈ ℚ[x], a point P of the curve over a
field of characteristic 0 with d(P.1) ≠ 0 lies over every subfield containing the coordinates of `octicParam P`); and
the octic is irreducible, its three copies permuted by `pairSwap` being distinct.
Proved in the source as `Arithmetic.PlaneOctic.planeOctic_geometry` (project 12). -/

namespace PlaneOcticGeometry

noncomputable section
open NumberField IsDedekindDomain Height Module

section SubgroupCoreConditionCondition
variable {R : Type} [CommRing R]

def octicQuartic (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def planeOctic (u : Fin 4 → R) : R := octicQuartic ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def pairSwap (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

variable (R) in
def ellipticAffinePoints : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def octicParam (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end SubgroupCoreConditionCondition

def PlaneOcticParametrization : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ planeOctic u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ ellipticAffinePoints K, u = c • octicParam P

def OcticParamBirational : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ ellipticAffinePoints K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, octicParam P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def PlaneOcticIrreducible : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (planeOctic ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ planeOctic (u ∘ pairSwap j) = 0}

end

def Statement : Prop := PlaneOcticParametrization ∧ OcticParamBirational ∧ PlaneOcticIrreducible

end PlaneOcticGeometry
