import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Anchored rational distance sets, with one explicit `B = rangeInProof_9 arithmeticInProof_331`
(`B g = G^[99^12] g`, `G b = (b+2)^(b+2) + (b+1) ∑_{e,H,d,n ≤ b} arithmeticInProof_331 e H d n`): if `S ⊆ ℝ²` has all
pairwise distances rational and contains 20 distinct anchors `p i` (`p 0, p 1, p 2` not collinear) whose pairwise
distances are rationals of naive height `≤ g`, then (1) some line or circle misses at most 4 points of `S`, or all
distances from points of `S` to the anchors are rationals of naive height `≤ B g`; (2) the same with `#S ≤ B g` as
second alternative; (3) `S` lies on the zero set of a nonzero real polynomial of total degree `≤ B g`; (4) every ball
of radius `ρ` contains a ball of radius `ρ / (B g + 1)` disjoint from `S`.
Proved in the source as `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredRationalDistance`
(project 05). -/

namespace AnchoredRationalDistance

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def lamIdentity_11 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

noncomputable section

open NumberField IsDedekindDomain Real Module Polynomial

def corollariesInProof_176 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

def corollariesInProof_155 (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

def corollariesInProof_165 (e H : ℕ) : ℕ := (2 * H * H + 1) ^ (e * e)

def corollariesInProof_96 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

def arithmeticAbelianHeights_7 (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

def corollariesInProof_54 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e (H * H) * 2) ^ 4 + 1

def corollariesInProof_115 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

def corollariesInProof_325 (e H : ℕ) : ℕ := (e + 1) * corollariesInProof_176 e H ^ (e + 1) + corollariesInProof_176 e H ^ e

def corollariesInProof_191 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * corollariesInProof_325 e H + 1) ^ e * corollariesInProof_155 e (corollariesInProof_176 e H) + 1

def corollariesInProof_291 (e H : ℕ) : ℕ := corollariesInProof_176 e H + corollariesInProof_176 (2 * e + 1) (corollariesInProof_191 e H)

def corollariesInProof_95 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def corollariesInProof_100 (e H : ℕ) : ℕ := H + corollariesInProof_176 e H + corollariesInProof_115 (2 * e + 1) (corollariesInProof_291 e H)

def corollariesInProof_102 (e H : ℕ) : ℕ :=
  e * corollariesInProof_54 e (e * H) + e * corollariesInProof_54 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

def factorialInProof_8 (e H : ℕ) : ℕ := corollariesInProof_54 e (corollariesInProof_96 e H + 1) * (e + 2) + 1

def corollariesInProof_250 (e H : ℕ) : ℕ := e * (corollariesInProof_165 e H + 1)

def corollariesInProof_254 (e H : ℕ) : ℕ := 2 * (((corollariesInProof_165 e H + 1) * (2 * H) ^ corollariesInProof_165 e H) ^ e) ^ 2

def corollariesInProof_91 (e H n : ℕ) : ℕ := (n + 1) * (corollariesInProof_250 e H + 1)

def corollariesInProof_36 (e H _n : ℕ) : ℕ :=
  (e + 2) * corollariesInProof_54 (corollariesInProof_250 e H) (corollariesInProof_254 e H) + corollariesInProof_254 e H * (H * corollariesInProof_96 e H) ^ e + 1

def descendedBlowupData (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (corollariesInProof_95 s.1, corollariesInProof_100 s.1 s.2.1, s.1 * (s.2.2 + 1))

def maxDescendedBlowupData_2 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_91 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_91 s.1 s.2.1 s.2.2) (maxDescendedBlowupData_2 k (descendedBlowupData s))

def maxDescendedBlowupData : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_36 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_36 s.1 s.2.1 s.2.2)
      (maxDescendedBlowupData k (descendedBlowupData s) + corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
        factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1))

def corollariesInProof_24 (e H n : ℕ) : ℕ := maxDescendedBlowupData_2 e (e, H + 1, n)

def corollariesInProof_27 (e H n : ℕ) : ℕ := maxDescendedBlowupData e (e, H + 1, n)

def corollariesInProof_48 (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

end

section

open NumberField Module

def arithmeticInProof_91 : ℕ → ℕ → ℕ → ℕ → ℕ := corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 lamIdentity_11

def arithmeticInProof_331 (e H d n : ℕ) : ℕ := arithmeticInProof_91 e H d n + arithmeticInProof_131 e H n

end

noncomputable section

section

open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

end

section

open NumberField IsDedekindDomain Module Polynomial

def affineLine (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def NaiveHeightLE (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def RationalDistHeightLE {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, NaiveHeightLE g t ∧ dist p q = t

def boxSumStep (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def iterate99Pow (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

end

section Metric

variable {α : Type} [PseudoMetricSpace α]

def IsAnchorFamily {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, RationalDistHeightLE g (p i) (p j)

def AnchorDistHeightLE {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, RationalDistHeightLE b z (p i)

end Metric

def IsLineOrCircle (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = affineLine a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def IsAnchoredDistanceSet (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsRationalDistanceSet S ∧ IsAnchorFamily g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def AnchoredLineCircleOrHeight (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsAnchoredDistanceSet g S p → (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ AnchorDistHeightLE (B g) S p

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

def rangeInProof_9 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (boxSumStep A) 12

end

def Statement : Prop :=
  AnchoredLineCircleOrHeight (rangeInProof_9 arithmeticInProof_331) ∧
    AnchoredLineCircleOrCard (rangeInProof_9 arithmeticInProof_331) ∧
      AnchoredOnAlgebraicCurve (rangeInProof_9 arithmeticInProof_331) ∧
        AnchoredPorous (rangeInProof_9 arithmeticInProof_331)

end AnchoredRationalDistance
