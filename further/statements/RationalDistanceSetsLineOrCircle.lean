import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets on a line or circle: if a set of points in the Euclidean plane all of whose pairwise
distances are rational has more than `ack 12 5` points (`ack` is Mathlib's Ackermann function), then all but at
most 4 of its points lie on one line, or all but at most 3 of its points lie on one circle.
Proved in the source as `Arithmetic.CurveAndDistanceBounds.rationalDistance_lineOrCircle` (project 03). -/

namespace RationalDistanceSetsLineOrCircle

noncomputable section

section
open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

end

def RationalDistanceLineOrCircle (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

end

def Statement : Prop := RationalDistanceLineOrCircle (ack 12 5)

end RationalDistanceSetsLineOrCircle
