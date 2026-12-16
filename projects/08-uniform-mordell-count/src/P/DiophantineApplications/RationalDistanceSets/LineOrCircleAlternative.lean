module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

def EncardEuclideanGeometryCondition (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, CorollariesCondition_6 S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def CorollariesCondition_295 : Prop := ∀ B : ℕ, EncardCollinearCondition B → EncardEuclideanGeometryCondition (B + 7)

def RationalDistanceLineOrCircle (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def CorollariesCondition_338 : Prop :=
  ∀ N B : ℕ, RationalDistanceNearLineOrCircle N → EncardEuclideanGeometryCondition B → RationalDistanceLineOrCircle (N + B + 4)

end Corollaries.RationalDistanceSets
