import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets in general position: a set of points in the Euclidean plane all of whose pairwise
distances are rational, with no three of its points collinear and no four concyclic, has at most `ack 12 5`
points (`ack` is Mathlib's Ackermann function).
Proved in the source as `Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition` (project 03). -/

namespace RationalDistanceSetsGeneralPosition

noncomputable section

section
open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

end

section
open NumberField Module Real IntermediateField

def RationalDistanceGeneralPosition (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

end

end

def Statement : Prop := RationalDistanceGeneralPosition (ack 12 5)

end RationalDistanceSetsGeneralPosition
