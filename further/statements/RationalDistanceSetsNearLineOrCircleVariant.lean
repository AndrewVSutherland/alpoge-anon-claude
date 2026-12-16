import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets near a line or circle: if a set of points in the Euclidean plane all of whose pairwise
distances are rational has more than `degreeBound 0` points, then all but at most 4 of its points lie on one line
or on one circle. Here `degreeBound 0 = jump^[16] G 0` with `G b = ack (4 * b + 21) (b + 5)` (Mathlib's Ackermann
function) and `jump G b = G^[G^[99] b] b`; it is far larger than `ack 21 5`.
Proved in the source as `Arithmetic.CurveBounds.rationalDistance_nearLineOrCircle` (project 08). -/

namespace RationalDistanceSetsNearLineOrCircleVariant

section
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end

noncomputable section

section
open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

end

section
open NumberField Module Real IntermediateField

def RationalDistanceNearLineOrCircle (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

end

end

section
open Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end

def Statement : Prop := RationalDistanceNearLineOrCircle (degreeBound 0)

end RationalDistanceSetsNearLineOrCircleVariant
