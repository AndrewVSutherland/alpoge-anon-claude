import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets near a line or circle: if a set of points in the Euclidean plane all of whose pairwise
distances are rational has more than `ack 12 5` points (`ack` is Mathlib's Ackermann function), then all but at
most 4 of its points lie on one line or on one circle.
Proved in the source as `Arithmetic.CurveAndDistanceBounds.rationalDistance_nearLineOrCircle` (project 03). -/

namespace RationalDistanceSetsNearLineOrCircle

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

def Statement : Prop := RationalDistanceNearLineOrCircle (ack 12 5)

end RationalDistanceSetsNearLineOrCircle
