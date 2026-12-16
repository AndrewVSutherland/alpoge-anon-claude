module
public import P.DiophantineApplications.ConsecutiveSquareValues.NaiveHeightLE
public import P.DiophantineApplications.ConsecutiveSquareValues.AffineLine

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

section Metric

variable {α : Type} [PseudoMetricSpace α]

def IsAnchorFamily {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, RationalDistHeightLE g (p i) (p j)

def AnchorDistHeightLE {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, RationalDistHeightLE b z (p i)

def InjectiveRangeCondition_6 (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), IsAnchorFamily g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → AnchorDistHeightLE g (Set.range w) u → AnchorDistHeightLE b (S ∩ Γ) u

end Metric

def IsLineOrCircle (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = affineLine a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def IsAnchoredDistanceSet (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsRationalDistanceSet S ∧ IsAnchorFamily g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def EuclideanSpaceDistConditionCondition_2 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsRationalDistanceSet S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → InjectiveRangeCondition_6 2 g (B g) S (affineLine a b c)

def EuclideanSpaceDistConditionCondition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsRationalDistanceSet S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      InjectiveRangeCondition_6 3 g (B g) S (Metric.sphere c r)

def EuclideanSpaceCondition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → AnchorDistHeightLE (B g) S p ∨ ∃ Γ, IsLineOrCircle Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ AnchorDistHeightLE (B g) (S \ Γ) p

def AnchoredLineCircleOrHeight (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ AnchorDistHeightLE (B g) S p

def AnchoredLineCircleExceptionHeight (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p →
      (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4 ∧ AnchorDistHeightLE (B g) (S \ Γ) p) ∨
        AnchorDistHeightLE (B g) S p

def AnchoredLineCircleOrCard (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def AnchoredOnAlgebraicCurve (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def AnchoredPorous (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def InjectiveExceptionalCondition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, NaiveHeightLE g (P i).1 ∧ NaiveHeightLE g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → Exceptional (B g) ![x, y]

def InjectiveExceptionalCondition_2 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → CorollariesCondition_329 P →
    (∀ i, NaiveHeightLE g (P i).1 ∧ NaiveHeightLE g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        Exceptional (B g) ![x, y]

def ExceptionalCondition (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → Exceptional b ![x, y]

def rangeInProof_9 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (boxSumStep A) 12

end Corollaries.EffectiveNumberFieldBounds
