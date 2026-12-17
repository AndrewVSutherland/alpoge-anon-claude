import Mathlib

/-!
# Bridge: the rational-distance theorems answer the Erdős–Ulam problem negatively

* `FC.ErdosUlamProblem`: copies of `ErdosUlamProblem.PairwiseRationalDistances` and of the statements of
  `ErdosUlamProblem.erdos_ulam_problem` and `ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw`
  from FormalConjectures/Wikipedia/ErdosUlamProblem.lean (Formal Conjectures commit dafc97c4), each sorry'd
  theorem turned into a `def … : Prop` (`erdos_ulam_problem_statement`, `solymosi_de_zeeuw_statement`; the
  named hypotheses of the second become `∀`/`→`). No other change.
* The questions in FormalConjectures/ErdosProblems/{212,213}.lean at the same commit (Copyright 2025
  The Formal Conjectures Authors, Apache 2.0), as propositions under FC. For 213, the notation ℝ² is local,
  NonTrilinear is specialized to ℝ² and Set.Triplewise is copied as FC.Erdos213.Triplewise.
* Copies (without the `import` line; sha256 of each file recorded at its copy) of the standalone statements
  further/statements/<Name>.lean of the repository for
  `RationalDistanceSetsLineOrCircle` (project 03, bound `ack 12 5`),
  `RationalDistanceSetsLineOrCircleVariant` (project 08, bound `degreeBound 0`),
  `RationalDistanceSetsNearLineOrCircle` (project 03, `ack 12 5`),
  `RationalDistanceSetsNearLineOrCircleVariant` (project 08, `degreeBound 0`),
  `RationalDistanceSetsGeneralPosition` (project 03, `ack 12 5`) and
  `RationalDistanceSetsGeneralPositionVariant` (project 08, `degreeBound 0`).

The four line-or-circle statements all say that a rational-distance set with more than `N` points is, up to
finitely many points, collinear or cospherical (`LineOrCircleUpToFinite N`); from that, a dense set is impossible
(it would make a line or a circle dense) and the Solymosi–de Zeeuw statement follows. The general-position
statement rules out a dense set too: a dense set contains `N + 1` points with no three collinear and no four
concyclic, chosen one at a time outside the finitely many lines and circles through earlier points (a closed set
with empty interior).

Formal Conjectures states the Erdős–Ulam problem positively (`∃ S, Dense S ∧ PairwiseRationalDistances S`) and
conjectures the answer no; the theorems `fc_not_erdos_ulam_*` below prove its negation.

The final section identifies the complex-plane formulation (Erdős 212) with this question. It also shows
that a bound N in general position is equivalent to the nonexistence of an integer-distance configuration
of size N + 1 (Erdős 213), by clearing denominators. In particular a positive answer to 212 would imply a
positive answer to 213, independently of the statements of projects 03 and 08.
-/

namespace FC.ErdosUlamProblem

open EuclideanSpace

/-- A set of points of the plane has **pairwise rational distances** if the distance between any
two of its points is a rational number. -/
def PairwiseRationalDistances (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)

/--
**The Erdős–Ulam problem (Ulam 1945).**

Is there a dense subset of the plane whose points are at pairwise rational distances?
Conjecturally, no such set exists. Solymosi and de Zeeuw [SdZ10] proved that if a
rational-distance set has infinitely many points on a line or circle, all but finitely many
points lie on that line or circle.
-/
def erdos_ulam_problem_statement : Prop :=
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ PairwiseRationalDistances S

/--
If a plane set with pairwise rational distances has infinitely many points on a line or
circle, all but finitely many of its points are contained in a line or circle.
This is the finite-exception corollary of [SdZ10, Theorem 2.2], whose sharper bounds are
four exceptions for a line and three for a circle.
-/
def solymosi_de_zeeuw_statement : Prop :=
    ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), PairwiseRationalDistances S →
    ((∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ∃ t : ℝ, x = a + t • (b - a)}.Infinite) ∨
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c = ρ}.Infinite)) →
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (b - a)}.Finite) ∨
    (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c ≠ ρ}.Finite)

end FC.ErdosUlamProblem

namespace FC.Erdos212

def erdos_212_statement : Prop :=
    ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast

end FC.Erdos212

namespace FC.Erdos213

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The body of Set.Triplewise from FormalConjecturesForMathlib/Data/Set/Triplewise.lean. -/
def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- EuclideanGeometry.NonTrilinear from FormalConjecturesForMathlib/Geometry/2d.lean,
specialized to the plane. -/
def NonTrilinear (A : Set ℝ²) : Prop :=
  Triplewise A (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

def erdos_213_statement : Prop := ∀ n : ℕ, n ≥ 4 → Erdos213For n

end FC.Erdos213

section StatementCopy

-- Copy of further/statements/RationalDistanceSetsLineOrCircle.lean of the repository (sha256 417a9f72f93c9e81062b486ce7dba73bd64503e4d4120c7ab389f01b798a97a0), without its import line.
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

-- Copy of further/statements/RationalDistanceSetsLineOrCircleVariant.lean of the repository (sha256 daa137c1becd51250d24582ef659dd7122b0f45802bb6ea8f43a9f6d724d5c41), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets on a line or circle: if a set of points in the Euclidean plane all of whose pairwise
distances are rational has more than `degreeBound 0` points, then all but at most 4 of its points lie on one line,
or all but at most 3 lie on one circle. Here `degreeBound 0 = jump^[16] G 0` with `G b = ack (4 * b + 21) (b + 5)`
(Mathlib's Ackermann function) and `jump G b = G^[G^[99] b] b`; it is far larger than `ack 21 5`.
Proved in the source as `Arithmetic.CurveBounds.rationalDistance_lineOrCircle` (project 08). -/

namespace RationalDistanceSetsLineOrCircleVariant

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

def RationalDistanceLineOrCircle (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

end

section
open Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end

def Statement : Prop := RationalDistanceLineOrCircle (degreeBound 0)

end RationalDistanceSetsLineOrCircleVariant

-- Copy of further/statements/RationalDistanceSetsNearLineOrCircle.lean of the repository (sha256 03f4fbbb53a82c184276cee2eb3f0029c95ca167f3c7bbff9e9f51e04519aa9c), without its import line.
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

-- Copy of further/statements/RationalDistanceSetsNearLineOrCircleVariant.lean of the repository (sha256 6edeedfd080a6b6b9c66d3cc94f482bd1a23cfebf97e2656cf52a2f7003269e8), without its import line.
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

-- Copy of further/statements/RationalDistanceSetsGeneralPosition.lean of the repository (sha256 a91569505eec98757b58ef3ded0d5919b9ba9a3dea2a8bb9ac22fc504d6c7489), without its import line.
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

-- Copy of further/statements/RationalDistanceSetsGeneralPositionVariant.lean of the repository (sha256 054be821dda7ad3fc812c39bacde0993672503283c218e740a5ea225cdb35ef8), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Rational-distance sets in general position: a set of points in the Euclidean plane all of whose pairwise
distances are rational, with no three of its points collinear and no four concyclic, has at most `degreeBound 0`
points. Here `degreeBound 0 = jump^[16] G 0` with `G b = ack (4 * b + 21) (b + 5)` (Mathlib's Ackermann function)
and `jump G b = G^[G^[99] b] b`; it is far larger than `ack 21 5`.
Proved in the source as `Arithmetic.CurveBounds.rationalDistance_generalPosition` (project 08). -/

namespace RationalDistanceSetsGeneralPositionVariant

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

def RationalDistanceGeneralPosition (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

end

end

section
open Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end

def Statement : Prop := RationalDistanceGeneralPosition (degreeBound 0)

end RationalDistanceSetsGeneralPositionVariant

end StatementCopy

namespace ErdosUlamBridge

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Common form of the four line-or-circle statements -/

/-- What the four line-or-circle statements have in common: a rational-distance set with more than `N`
points is, up to finitely many points, collinear or cospherical. -/
def LineOrCircleUpToFinite (N : ℕ) : Prop :=
  ∀ S : Set ℝ², FC.ErdosUlamProblem.PairwiseRationalDistances S → (N : ℕ∞) < S.encard →
    ∃ T ⊆ S, (S \ T).Finite ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

theorem upToFinite_of_lineOrCircle {N : ℕ}
    (h : RationalDistanceSetsLineOrCircle.RationalDistanceLineOrCircle N) : LineOrCircleUpToFinite N := by
  intro S hrat hN
  obtain ⟨T, hTS, ⟨hcol, h4⟩ | ⟨hcos, h3⟩⟩ := h S hrat hN
  · exact ⟨T, hTS, Set.finite_of_encard_le_coe h4, Or.inl hcol⟩
  · exact ⟨T, hTS, Set.finite_of_encard_le_coe h3, Or.inr hcos⟩

theorem upToFinite_of_lineOrCircleVariant {N : ℕ}
    (h : RationalDistanceSetsLineOrCircleVariant.RationalDistanceLineOrCircle N) :
    LineOrCircleUpToFinite N :=
  upToFinite_of_lineOrCircle h

theorem upToFinite_of_nearLineOrCircle {N : ℕ}
    (h : RationalDistanceSetsNearLineOrCircle.RationalDistanceNearLineOrCircle N) :
    LineOrCircleUpToFinite N := by
  intro S hrat hN
  obtain ⟨T, hTS, h4, hT⟩ := h S hrat hN
  exact ⟨T, hTS, Set.finite_of_encard_le_coe h4, hT⟩

theorem upToFinite_of_nearLineOrCircleVariant {N : ℕ}
    (h : RationalDistanceSetsNearLineOrCircleVariant.RationalDistanceNearLineOrCircle N) :
    LineOrCircleUpToFinite N :=
  upToFinite_of_nearLineOrCircle h

/-! ### Lines and circles are small -/

/-- A dense subset of the plane is infinite. -/
theorem infinite_of_dense {S : Set ℝ²} (hS : Dense S) : S.Infinite := by
  intro hfin
  have h : S = Set.univ := by
    rw [← hfin.isClosed.closure_eq, hS.closure_eq]
  exact Set.infinite_univ (h ▸ hfin)

/-- A collinear subset of the plane does not span it. -/
theorem affineSpan_ne_top_of_collinear {T : Set ℝ²} (hT : Collinear ℝ T) : affineSpan ℝ T ≠ ⊤ := by
  intro htop
  have hdir : vectorSpan ℝ T = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have h1 : Module.rank ℝ (vectorSpan ℝ T) ≤ 1 := hT
  rw [hdir, rank_top, ← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin] at h1
  have h2 : (2 : ℕ) ≤ 1 := by exact_mod_cast h1
  omega

/-- The line spanned by a collinear set is closed with empty interior. -/
theorem interior_affineSpan_eq_empty_of_collinear {T : Set ℝ²} (hT : Collinear ℝ T) :
    interior (affineSpan ℝ T : Set ℝ²) = ∅ := by
  by_contra hne
  have hne' : (interior (convexHull ℝ (affineSpan ℝ T : Set ℝ²))).Nonempty := by
    rw [(AffineSubspace.convex _).convexHull_eq]
    exact Set.nonempty_iff_ne_empty.mpr hne
  have htop := affineSpan_eq_top_of_nonempty_interior hne'
  rw [AffineSubspace.affineSpan_coe] at htop
  exact affineSpan_ne_top_of_collinear hT htop

/-- A collinear subset of the plane is not dense. -/
theorem not_dense_of_collinear {T : Set ℝ²} (hT : Collinear ℝ T) : ¬ Dense T := by
  intro hd
  have hcl : IsClosed (affineSpan ℝ T : Set ℝ²) := AffineSubspace.closed_of_finiteDimensional _
  have huniv : (affineSpan ℝ T : Set ℝ²) = Set.univ := by
    rw [← hcl.closure_eq]
    exact Set.eq_univ_of_univ_subset
      (hd.closure_eq ▸ closure_mono (subset_affineSpan ℝ T))
  apply affineSpan_ne_top_of_collinear hT
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  rw [← SetLike.mem_coe, huniv]
  trivial

/-- A cospherical subset of the plane is not dense. -/
theorem not_dense_of_cospherical {T : Set ℝ²} (hT : EuclideanGeometry.Cospherical T) :
    ¬ Dense T := by
  intro hd
  obtain ⟨c, r, hcr⟩ := hT
  have hcl : IsClosed (Metric.sphere c r) := Metric.isClosed_sphere
  have hsub : T ⊆ Metric.sphere c r := fun p hp => Metric.mem_sphere.mpr (hcr p hp)
  have huniv : Metric.sphere c r = Set.univ := by
    rw [← hcl.closure_eq]
    exact Set.eq_univ_of_univ_subset (hd.closure_eq ▸ closure_mono hsub)
  have hc : c ∈ Metric.sphere c r := huniv ▸ Set.mem_univ c
  obtain ⟨q, hq⟩ := exists_ne c
  have hq' : q ∈ Metric.sphere c r := huniv ▸ Set.mem_univ q
  rw [Metric.mem_sphere] at hc hq'
  rw [dist_self] at hc
  rw [← hc] at hq'
  exact hq (dist_eq_zero.mp hq')

/-! ### From the common form to the two Formal Conjectures statements -/

/-- **Generic form.** If every rational-distance set with more than `N` points is, up to finitely many
points, collinear or cospherical, then no rational-distance set is dense in the plane. -/
theorem not_erdos_ulam_of_upToFinite {N : ℕ} (h : LineOrCircleUpToFinite N) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement := by
  rintro ⟨S, hS, hrat⟩
  have hinf := infinite_of_dense hS
  have hN : (N : ℕ∞) < S.encard := by rw [hinf.encard_eq]; exact ENat.natCast_lt_top N
  obtain ⟨T, hTS, hfin, hT⟩ := h S hrat hN
  -- all of `S` but a finite set lies in `T`, so `T` is dense
  have hdense : Dense T :=
    (hS.sdiff_finite hfin).mono fun x hx => by
      by_contra hxT
      exact hx.2 ⟨hx.1, hxT⟩
  rcases hT with hcol | hcos
  · exact not_dense_of_collinear hcol hdense
  · exact not_dense_of_cospherical hcos hdense

/-- **Generic form.** The same hypothesis implies the Solymosi–de Zeeuw finite-exception statement. -/
theorem solymosi_de_zeeuw_of_upToFinite {N : ℕ} (h : LineOrCircleUpToFinite N) :
    FC.ErdosUlamProblem.solymosi_de_zeeuw_statement := by
  intro S hrat hstr
  have hinf : S.Infinite := by
    rcases hstr with ⟨a, b, -, hab⟩ | ⟨c, ρ, -, hc⟩
    · exact hab.mono (Set.sep_subset _ _)
    · exact hc.mono (Set.sep_subset _ _)
  have hN : (N : ℕ∞) < S.encard := by rw [hinf.encard_eq]; exact ENat.natCast_lt_top N
  obtain ⟨T, hTS, hfin, hT⟩ := h S hrat hN
  -- `T` is infinite, since it misses only finitely many points of the infinite set `S`
  have hTi : T.Infinite :=
    (hinf.sdiff hfin).mono fun x hx => by
      by_contra hxT
      exact hx.2 ⟨hx.1, hxT⟩
  rcases hT with hcol | hcos
  · left
    obtain ⟨a, ha, b, hb, hab⟩ := hTi.nontrivial
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).mp hcol
    obtain ⟨rb, hrb⟩ := hv b hb
    have hrb0 : rb ≠ 0 := by
      rintro rfl
      apply hab
      rw [hrb, zero_smul, zero_vadd]
    have hba : b - a = rb • v := by rw [hrb, vadd_eq_add, add_sub_cancel_right]
    refine ⟨a, b, hab, hfin.subset ?_⟩
    rintro x ⟨hxS, hx⟩
    refine ⟨hxS, fun hxT => hx ?_⟩
    obtain ⟨r, hr⟩ := hv x hxT
    refine ⟨r / rb, ?_⟩
    rw [hba, smul_smul, div_mul_cancel₀ r hrb0, hr, vadd_eq_add, add_comm]
  · right
    obtain ⟨c, ρ, hcρ⟩ := hcos
    obtain ⟨p, hpT, hpc⟩ := (hTi.sdiff (Set.finite_singleton c)).nonempty
    have hρ : 0 < ρ := by
      rw [← hcρ p hpT]
      exact dist_pos.mpr hpc
    refine ⟨c, ρ, hρ, hfin.subset ?_⟩
    rintro x ⟨hxS, hx⟩
    exact ⟨hxS, fun hxT => hx (hcρ x hxT)⟩

/-! ### General position -/

/-- No three points collinear and no four cospherical (the hypotheses of `RationalDistanceSetsGeneralPosition`). -/
def InGeneralPosition (F : Set ℝ²) : Prop :=
  (∀ T ⊆ F, T.encard = 3 → ¬ Collinear ℝ T) ∧
    (∀ T ⊆ F, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T)

/-- The points `x` with `{a, b, c, x}` cospherical, for non-collinear `a, b, c`, lie on one circle. -/
theorem circle_cover (a b c : ℝ²) : ∃ K : Set ℝ², IsClosed K ∧ interior K = ∅ ∧
    ∀ x, ¬ Collinear ℝ ({a, b, c} : Set ℝ²) →
      EuclideanGeometry.Cospherical (insert x ({a, b, c} : Set ℝ²)) → x ∈ K := by
  by_cases hcol : Collinear ℝ ({a, b, c} : Set ℝ²)
  · exact ⟨∅, isClosed_empty, interior_empty, fun x h => absurd hcol h⟩
  · have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
    let s : Affine.Simplex ℝ ℝ² 2 := ⟨![a, b, c], hind⟩
    refine ⟨Metric.sphere s.circumcenter s.circumradius, Metric.isClosed_sphere,
      interior_sphere' _ _, ?_⟩
    rintro x - ⟨o, r, hor⟩
    have htop : affineSpan ℝ (Set.range s.points) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
    have hcs : (⟨o, r⟩ : EuclideanGeometry.Sphere ℝ²) = s.circumsphere := by
      apply s.circumsphere_unique_dist_eq.2
      refine ⟨by rw [htop]; exact AffineSubspace.mem_top _ _ _, ?_⟩
      rintro p ⟨i, rfl⟩
      show dist (s.points i) o = r
      fin_cases i <;> exact hor _ (by simp [s])
    have hx : dist x o = r := hor x (Set.mem_insert _ _)
    rw [Metric.mem_sphere, Affine.Simplex.circumcenter, Affine.Simplex.circumradius, ← hcs]
    exact hx

/-- The circle (or empty set) given by `circle_cover`. -/
noncomputable def circ (a b c : ℝ²) : Set ℝ² := (circle_cover a b c).choose

theorem circ_spec (a b c : ℝ²) : IsClosed (circ a b c) ∧ interior (circ a b c) = ∅ ∧
    ∀ x, ¬ Collinear ℝ ({a, b, c} : Set ℝ²) →
      EuclideanGeometry.Cospherical (insert x ({a, b, c} : Set ℝ²)) → x ∈ circ a b c :=
  (circle_cover a b c).choose_spec

/-- The points to avoid when adding a point to `F`: the lines through two points of `F` (which contain
the points of `F`) and the circles through three non-collinear points of `F`. -/
noncomputable def bad (F : Finset ℝ²) : Set ℝ² :=
  ⋃ q ∈ F ×ˢ F ×ˢ F, ((affineSpan ℝ {q.1, q.2.1} : Set ℝ²) ∪ circ q.1 q.2.1 q.2.2)

theorem interior_biUnion_eq_empty {ι : Type*} (s : Finset ι) (f : ι → Set ℝ²)
    (hc : ∀ i, IsClosed (f i)) (hi : ∀ i, interior (f i) = ∅) : interior (⋃ i ∈ s, f i) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Set.union_comm,
      interior_union_isClosed_of_interior_empty (isClosed_biUnion_finset fun i _ => hc i) (hi a), ih]

/-- A dense set has a point outside `bad F`. -/
theorem exists_mem_not_mem_bad {S : Set ℝ²} (hS : Dense S) (F : Finset ℝ²) :
    ∃ x ∈ S, x ∉ bad F := by
  have hc : ∀ q : ℝ² × ℝ² × ℝ²,
      IsClosed ((affineSpan ℝ {q.1, q.2.1} : Set ℝ²) ∪ circ q.1 q.2.1 q.2.2) := fun q =>
    (AffineSubspace.closed_of_finiteDimensional _).union (circ_spec _ _ _).1
  have hi : ∀ q : ℝ² × ℝ² × ℝ²,
      interior ((affineSpan ℝ {q.1, q.2.1} : Set ℝ²) ∪ circ q.1 q.2.1 q.2.2) = ∅ := fun q => by
    rw [interior_union_isClosed_of_interior_empty (AffineSubspace.closed_of_finiteDimensional _)
      (circ_spec _ _ _).2.1]
    exact interior_affineSpan_eq_empty_of_collinear (collinear_pair ℝ _ _)
  have hcl : IsClosed (bad F) := isClosed_biUnion_finset fun q _ => hc q
  have hint : interior (bad F) = ∅ := interior_biUnion_eq_empty _ _ hc hi
  have hd : Dense (bad F)ᶜ := interior_eq_empty_iff_dense_compl.mp hint
  obtain ⟨x, hxB, hxS⟩ := hS.inter_open_nonempty _ hcl.isOpen_compl hd.nonempty
  exact ⟨x, hxS, hxB⟩

/-- Adding a point outside `bad F` keeps general position. -/
theorem gp_insert {F : Finset ℝ²} (hF : InGeneralPosition (F : Set ℝ²)) {x : ℝ²} (hx : x ∉ bad F) :
    x ∉ F ∧ InGeneralPosition (insert x (F : Set ℝ²)) := by
  have hmem : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      x ∉ (affineSpan ℝ {a, b} : Set ℝ²) ∧ x ∉ circ a b c := by
    intro a ha b hb c hc
    have : x ∉ (affineSpan ℝ {a, b} : Set ℝ²) ∪ circ a b c := fun h =>
      hx (Set.mem_biUnion (x := (a, b, c)) (by simp [ha, hb, hc]) h)
    exact not_or.mp this
  have hxF : x ∉ F := fun h =>
    (hmem x h x h x h).1 (subset_affineSpan ℝ _ (Set.mem_insert _ _))
  have hinF : ∀ {T : Set ℝ²}, T ⊆ insert x (F : Set ℝ²) → ∀ {y}, y ∈ T \ {x} → y ∈ F :=
    fun hT y hy => (Set.mem_insert_iff.mp (hT hy.1)).resolve_left hy.2
  have hsubF : ∀ {T : Set ℝ²}, T ⊆ insert x (F : Set ℝ²) → x ∉ T → T ⊆ (F : Set ℝ²) :=
    fun hT hxT y hy => (Set.mem_insert_iff.mp (hT hy)).resolve_left (fun h => hxT (h ▸ hy))
  refine ⟨hxF, ?_, ?_⟩
  · intro T hT h3 hcol
    by_cases hxT : x ∈ T
    · have h2 : (T \ {x}).encard = 2 := by
        rw [Set.encard_sdiff_singleton_of_mem hxT, h3]; rfl
      obtain ⟨a, b, hab, he⟩ := Set.encard_eq_two.mp h2
      have haT : a ∈ T \ {x} := he ▸ Set.mem_insert _ _
      have hbT : b ∈ T \ {x} := he ▸ Set.mem_insert_of_mem _ rfl
      exact (hmem a (hinF hT haT) b (hinF hT hbT) a (hinF hT haT)).1
        (hcol.mem_affineSpan_of_mem_of_ne haT.1 hbT.1 hxT hab)
    · exact hF.1 T (hsubF hT hxT) h3 hcol
  · intro T hT h4 hcos
    by_cases hxT : x ∈ T
    · have h3 : (T \ {x}).encard = 3 := by
        rw [Set.encard_sdiff_singleton_of_mem hxT, h4]; rfl
      obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Set.encard_eq_three.mp h3
      have haT : a ∈ T \ {x} := he ▸ Set.mem_insert _ _
      have hbT : b ∈ T \ {x} := he ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hcT : c ∈ T \ {x} := he ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      have hsub : ({a, b, c} : Set ℝ²) ⊆ (F : Set ℝ²) := by
        rw [← he]; exact fun y hy => hinF hT hy
      have hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
        hF.1 _ hsub (Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
      have hTeq : T = insert x ({a, b, c} : Set ℝ²) := by
        rw [← he, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxT]
      exact (hmem a (hinF hT haT) b (hinF hT hbT) c (hinF hT hcT)).2
        ((circ_spec a b c).2.2 x hnc (hTeq ▸ hcos))
    · exact hF.2 T (hsubF hT hxT) h4 hcos

/-- A dense set contains `n` points in general position, for every `n`. -/
theorem exists_gp_finset {S : Set ℝ²} (hS : Dense S) (n : ℕ) :
    ∃ F : Finset ℝ², (F : Set ℝ²) ⊆ S ∧ F.card = n ∧ InGeneralPosition (F : Set ℝ²) := by
  induction n with
  | zero =>
    refine ⟨∅, by simp, rfl, ?_, ?_⟩ <;>
    · intro T hT h
      rw [Finset.coe_empty, Set.subset_empty_iff] at hT
      subst hT
      simp at h
  | succ n ih =>
    obtain ⟨F, hFS, hcard, hF⟩ := ih
    obtain ⟨x, hxS, hxB⟩ := exists_mem_not_mem_bad hS F
    obtain ⟨hxF, hgp⟩ := gp_insert hF hxB
    refine ⟨insert x F, ?_, by rw [Finset.card_insert_of_notMem hxF, hcard], ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset hxS hFS
    · rwa [Finset.coe_insert]

/-- **Generic form.** The general-position bound `N` rules out a dense rational-distance set. -/
theorem not_erdos_ulam_of_generalPosition {N : ℕ}
    (h : RationalDistanceSetsGeneralPosition.RationalDistanceGeneralPosition N) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement := by
  rintro ⟨S, hS, hrat⟩
  obtain ⟨F, hFS, hcard, hgp⟩ := exists_gp_finset hS (N + 1)
  have hle := h F (fun p hp q hq => hrat p (hFS hp) q (hFS hq)) hgp.1 hgp.2
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  have : N + 1 ≤ N := by exact_mod_cast hle
  omega

/-! ### The bridge theorems -/

/-- Project 03's line-or-circle theorem (`ack 12 5`) answers the Erdős–Ulam problem: there is no dense
subset of the plane with pairwise rational distances. -/
theorem fc_not_erdos_ulam_of_alpoge (h : RationalDistanceSetsLineOrCircle.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_upToFinite (upToFinite_of_lineOrCircle h)

/-- Project 03's line-or-circle theorem implies `erdos_ulam_problem.variants.solymosi_de_zeeuw`. -/
theorem fc_solymosi_de_zeeuw_of_alpoge (h : RationalDistanceSetsLineOrCircle.Statement) :
    FC.ErdosUlamProblem.solymosi_de_zeeuw_statement :=
  solymosi_de_zeeuw_of_upToFinite (upToFinite_of_lineOrCircle h)

/-- Project 08's line-or-circle theorem (`degreeBound 0`) answers the Erdős–Ulam problem. -/
theorem fc_not_erdos_ulam_of_alpoge_variant (h : RationalDistanceSetsLineOrCircleVariant.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_upToFinite (upToFinite_of_lineOrCircleVariant h)

/-- Project 08's line-or-circle theorem implies `erdos_ulam_problem.variants.solymosi_de_zeeuw`. -/
theorem fc_solymosi_de_zeeuw_of_alpoge_variant (h : RationalDistanceSetsLineOrCircleVariant.Statement) :
    FC.ErdosUlamProblem.solymosi_de_zeeuw_statement :=
  solymosi_de_zeeuw_of_upToFinite (upToFinite_of_lineOrCircleVariant h)

/-- Project 03's near-line-or-circle theorem (`ack 12 5`) answers the Erdős–Ulam problem. -/
theorem fc_not_erdos_ulam_of_alpoge_near (h : RationalDistanceSetsNearLineOrCircle.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_upToFinite (upToFinite_of_nearLineOrCircle h)

/-- Project 03's near-line-or-circle theorem implies `erdos_ulam_problem.variants.solymosi_de_zeeuw`. -/
theorem fc_solymosi_de_zeeuw_of_alpoge_near (h : RationalDistanceSetsNearLineOrCircle.Statement) :
    FC.ErdosUlamProblem.solymosi_de_zeeuw_statement :=
  solymosi_de_zeeuw_of_upToFinite (upToFinite_of_nearLineOrCircle h)

/-- Project 08's near-line-or-circle theorem (`degreeBound 0`) answers the Erdős–Ulam problem. -/
theorem fc_not_erdos_ulam_of_alpoge_near_variant
    (h : RationalDistanceSetsNearLineOrCircleVariant.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_upToFinite (upToFinite_of_nearLineOrCircleVariant h)

/-- Project 08's near-line-or-circle theorem implies `erdos_ulam_problem.variants.solymosi_de_zeeuw`. -/
theorem fc_solymosi_de_zeeuw_of_alpoge_near_variant
    (h : RationalDistanceSetsNearLineOrCircleVariant.Statement) :
    FC.ErdosUlamProblem.solymosi_de_zeeuw_statement :=
  solymosi_de_zeeuw_of_upToFinite (upToFinite_of_nearLineOrCircleVariant h)

/-- Project 03's general-position theorem (`ack 12 5`) answers the Erdős–Ulam problem. -/
theorem fc_not_erdos_ulam_of_alpoge_generalPosition
    (h : RationalDistanceSetsGeneralPosition.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_generalPosition h

/-- Project 08's general-position theorem (`degreeBound 0`) answers the Erdős–Ulam problem. -/
theorem fc_not_erdos_ulam_of_alpoge_generalPosition_variant
    (h : RationalDistanceSetsGeneralPositionVariant.Statement) :
    ¬ FC.ErdosUlamProblem.erdos_ulam_problem_statement :=
  not_erdos_ulam_of_generalPosition h

/-! ### Erdős 212 and 213 in Formal Conjectures -/

/-- The complex formulation and the Euclidean-plane formulation of Erdős–Ulam agree. -/
theorem erdos212_iff_erdos_ulam :
    FC.Erdos212.erdos_212_statement ↔ FC.ErdosUlamProblem.erdos_ulam_problem_statement := by
  let e := Complex.orthonormalBasisOneI.repr
  constructor
  · rintro ⟨S, hd, hp⟩
    refine ⟨e '' S, e.surjective.denseRange.dense_image e.continuous hd, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [e.isometry.dist_eq]
    by_cases h : x = y
    · exact ⟨0, by simp [h]⟩
    obtain ⟨q, hq⟩ := hp hx hy h
    exact ⟨q, hq.symm⟩
  · rintro ⟨S, hd, hp⟩
    refine ⟨e.symm '' S, e.symm.surjective.denseRange.dense_image e.symm.continuous hd, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    obtain ⟨q, hq⟩ := hp x hx y hy
    exact ⟨q, by rw [e.symm.isometry.dist_eq, hq]⟩

/-- Convert the triplewise and four-point conditions to the cardinal formulation. -/
theorem inGeneralPosition_iff {S : Set ℝ²} (hf : S.Finite) :
    InGeneralPosition S ↔ FC.Erdos213.NonTrilinear S ∧
      ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q := by
  constructor
  · rintro ⟨h₃, h₄⟩
    constructor
    · intro x hx y hy z hz hxy hyz hxz
      exact h₃ {x, y, z} (by simp [Set.insert_subset_iff, hx, hy, hz])
        (Set.encard_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
    · rintro Q ⟨hQ, hn⟩
      exact h₄ Q hQ (by rw [← (hf.subset hQ).cast_ncard_eq, hn]; norm_num)
  · rintro ⟨h₃, h₄⟩
    constructor
    · intro T hT hn
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp hn
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hT
      exact h₃ hT.1 hT.2.1 hT.2.2 hxy hyz hxz
    · intro T hT hn
      exact h₄ T ⟨hT, by simp [Set.ncard_def, hn]⟩

/-- An integer-distance configuration also satisfies the rational-distance bound at the same size. -/
theorem erdos213_le {N n : ℕ}
    (h : RationalDistanceSetsGeneralPosition.RationalDistanceGeneralPosition N)
    (hn : FC.Erdos213.Erdos213For n) : n ≤ N := by
  obtain ⟨S, hf, rfl, h₃, h₄, hp⟩ := hn
  have hr : FC.ErdosUlamProblem.PairwiseRationalDistances S := by
    intro x hx y hy
    by_cases he : x = y
    · exact ⟨0, by simp [he]⟩
    obtain ⟨z, hz⟩ := hp hx hy he
    exact ⟨z, by simpa using hz.symm⟩
  obtain ⟨ht, hq⟩ := (inGeneralPosition_iff hf).mpr ⟨h₃, h₄⟩
  have hle := h S hr ht hq
  rw [← hf.cast_ncard_eq] at hle
  exact_mod_cast hle

/-- Clear all distance denominators using a single positive integral scale. -/
theorem clear_distance_denominators {S : Set ℝ²} (hf : S.Finite)
    (hr : FC.ErdosUlamProblem.PairwiseRationalDistances S) :
    ∃ d : ℕ, 0 < d ∧ ((fun x : ℝ² => (d : ℝ) • x) '' S).Pairwise
      (fun x y => dist x y ∈ Set.range Int.cast) := by
  let := hf.fintype
  choose q hq using fun p : S × S => hr _ p.1.property _ p.2.property
  let d := ∏ p, (q p).den
  have hd : 0 < d := Finset.prod_pos (fun p _ => (q p).den_pos)
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  let p : S × S := (⟨x, hx⟩, ⟨y, hy⟩)
  have hdist : dist x y = (q p : ℝ) := hq p
  have hdvd : (q p).den ∣ d :=
    Finset.dvd_prod_of_mem (fun a => (q a).den) (Finset.mem_univ p)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q p).num, ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), hdist, Rat.cast_def, hk]
  push_cast
  have hne : ((q p).den : ℝ) ≠ 0 := by exact_mod_cast (q p).den_pos.ne'
  field_simp

/-- General position survives a nonzero dilation. Pull each test set back by the inverse
dilation, which takes lines to lines and spheres to spheres. -/
theorem InGeneralPosition.smul {S : Set ℝ²} (hg : InGeneralPosition S) {d : ℝ} (hd : d ≠ 0) :
    InGeneralPosition ((fun x : ℝ² => d • x) '' S) := by
  let g := fun x : ℝ² => d⁻¹ • x
  have hinj : Function.Injective g := smul_right_injective ℝ² (inv_ne_zero hd)
  have hsub : ∀ T ⊆ (fun x : ℝ² => d • x) '' S, g '' T ⊆ S := by
    rintro T ht _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := ht hx
    simpa only [g, inv_smul_smul₀ hd] using hy
  constructor
  · intro T ht hn hc
    apply hg.1 _ (hsub T ht) ((hinj.encard_image T).trans hn)
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hc ⊢
    obtain ⟨p, v, hv⟩ := hc
    refine ⟨g p, g v, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hv x hx
    exact ⟨r, by simp only [g, vadd_eq_add, smul_add, smul_comm d⁻¹ r]⟩
  · rintro T ht hn ⟨c, r, hc⟩
    apply hg.2 _ (hsub T ht) ((hinj.encard_image T).trans hn)
    refine ⟨g c, ‖d⁻¹‖ * r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (dist_smul₀ d⁻¹ x c).trans (by rw [hc x hx])

/-- The same threshold works in both formulations, even though the rational-distance
statement quantifies over arbitrary sets and the integer-distance question over finite ones. -/
theorem generalPosition_iff_not_erdos213For (N : ℕ) :
    RationalDistanceSetsGeneralPosition.RationalDistanceGeneralPosition N ↔
      ¬ FC.Erdos213.Erdos213For (N + 1) := by
  constructor
  · exact fun h he => (Nat.not_succ_le_self N) (erdos213_le h he)
  intro h S hr h₃ h₄
  by_contra! hlt
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr hlt
  obtain ⟨T, ht, hn⟩ := Set.exists_subset_encard_eq hle
  have hf := Set.finite_of_encard_eq_coe hn
  have hg : InGeneralPosition T :=
    ⟨fun U hu => h₃ U (hu.trans ht), fun U hu => h₄ U (hu.trans ht)⟩
  obtain ⟨d, hd, hp⟩ := clear_distance_denominators hf
    (fun x hx y hy => hr x (ht hx) y (ht hy))
  have hd' : (d : ℝ) ≠ 0 := by positivity
  let f := fun x : ℝ² => (d : ℝ) • x
  obtain ⟨ht₃, ht₄⟩ := (inGeneralPosition_iff (hf.image f)).mp (hg.smul hd')
  apply h
  refine ⟨f '' T, hf.image f, ?_, ht₃, ht₄, hp⟩
  rw [Set.ncard_image_of_injective T (show Function.Injective f from smul_right_injective ℝ² hd'),
    Set.ncard_def, hn, ENat.toNat_natCast]

theorem not_erdos213_of_generalPosition {N : ℕ}
    (h : RationalDistanceSetsGeneralPosition.RationalDistanceGeneralPosition N) :
    ¬ FC.Erdos213.erdos_213_statement := by
  intro he
  have := erdos213_le h (he (N + 4) (by omega))
  omega

theorem fc_not_erdos213_of_alpoge (h : RationalDistanceSetsGeneralPosition.Statement) :
    ¬ FC.Erdos213.erdos_213_statement :=
  not_erdos213_of_generalPosition h

theorem fc_not_erdos213_of_alpoge_variant
    (h : RationalDistanceSetsGeneralPositionVariant.Statement) :
    ¬ FC.Erdos213.erdos_213_statement :=
  not_erdos213_of_generalPosition h

/-- A dense rational-distance set would supply integer-distance configurations in general
position of every requested size. This implication needs no arithmetic hypothesis. -/
theorem erdos213_of_erdos212 (h : FC.Erdos212.erdos_212_statement) :
    FC.Erdos213.erdos_213_statement := by
  intro n hn
  by_contra hmiss
  have hgp := (generalPosition_iff_not_erdos213For (n - 1)).mpr
    (by rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)])
  exact not_erdos_ulam_of_generalPosition hgp (erdos212_iff_erdos_ulam.mp h)

theorem fc_not_erdos212_of_alpoge (h : RationalDistanceSetsGeneralPosition.Statement) :
    ¬ FC.Erdos212.erdos_212_statement :=
  mt erdos213_of_erdos212 (fc_not_erdos213_of_alpoge h)

theorem fc_not_erdos212_of_alpoge_variant
    (h : RationalDistanceSetsGeneralPositionVariant.Statement) :
    ¬ FC.Erdos212.erdos_212_statement :=
  mt erdos213_of_erdos212 (fc_not_erdos213_of_alpoge_variant h)

end ErdosUlamBridge

#print FC.ErdosUlamProblem.erdos_ulam_problem_statement
#print FC.ErdosUlamProblem.solymosi_de_zeeuw_statement
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge
#print axioms ErdosUlamBridge.fc_solymosi_de_zeeuw_of_alpoge
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge_variant
#print axioms ErdosUlamBridge.fc_solymosi_de_zeeuw_of_alpoge_variant
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge_near
#print axioms ErdosUlamBridge.fc_solymosi_de_zeeuw_of_alpoge_near
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge_near_variant
#print axioms ErdosUlamBridge.fc_solymosi_de_zeeuw_of_alpoge_near_variant
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge_generalPosition
#print axioms ErdosUlamBridge.fc_not_erdos_ulam_of_alpoge_generalPosition_variant
#print FC.Erdos212.erdos_212_statement
#print FC.Erdos213.erdos_213_statement
#print axioms ErdosUlamBridge.erdos212_iff_erdos_ulam
#print axioms ErdosUlamBridge.erdos213_of_erdos212
#print axioms ErdosUlamBridge.fc_not_erdos212_of_alpoge
#print axioms ErdosUlamBridge.fc_not_erdos212_of_alpoge_variant
#print axioms ErdosUlamBridge.erdos213_le
#print axioms ErdosUlamBridge.generalPosition_iff_not_erdos213For
#print axioms ErdosUlamBridge.fc_not_erdos213_of_alpoge
#print axioms ErdosUlamBridge.fc_not_erdos213_of_alpoge_variant
