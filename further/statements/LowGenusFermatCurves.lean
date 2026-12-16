import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Curves of genus at most one on the Fermat surfaces Σ xᵢᴺ = 0 in ℙ³: over every algebraically closed field k of
characteristic 0 and for N ≥ 7, the curves of genus ≤ 1 on the surface are exactly the lines `fermatLines k N` when
N ≠ 8, and for N = 8 those lines together with the curves `octicExtraCurves k`; moreover `fermatLines k N` has 3N²
members for every N > 0, `octicExtraCurves k` has 384 members, and the two families share no curve.
Proved in the source as `Arithmetic.PlaneOctic.lowGenusFermatCurves_classification` (project 12). -/

namespace LowGenusFermatCurves

noncomputable section

section
open Classical Polynomial IntermediateField Module

section SectionsConesFramesSeparatesData
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def functionFieldGenus : ℕ := finrank k (regularDifferentials k K)
end SectionsConesFramesSeparatesData

end

open NumberField IsDedekindDomain Height Module

section SubgroupCoreConditionCondition
variable {R : Type} [CommRing R]

def pairSwap (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

end SubgroupCoreConditionCondition

section Curves
variable (k : Type) [Field k]

def IsNonconstantTuple {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def homogeneousZeroLocus {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def lowGenusCurves (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  IsCurveFunctionField k L ∧ functionFieldGenus k L ≤ 1 ∧ IsNonconstantTuple k a ∧ ∑ i, a i ^ N = 0 ∧ C = homogeneousZeroLocus k a}

variable {k} in
def IsOnPairedLine {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def IsOnQuadricPair {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def fermatLines (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | IsOnPairedLine ζ η (x ∘ pairSwap j)}}

def octicExtraCurves : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | IsOnQuadricPair δ β γ (x ∘ pairSwap j)}}

end Curves

def LowGenusFermatClassification : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  lowGenusCurves k N = if N = 8 then fermatLines k N ∪ octicExtraCurves k else fermatLines k N

def FermatCurveCounts : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (fermatLines k N).ncard = 3 * N ^ 2) ∧ (octicExtraCurves k).ncard = 384 ∧ Disjoint (fermatLines k 8) (octicExtraCurves k)

end

def Statement : Prop := LowGenusFermatClassification ∧ FermatCurveCounts

end LowGenusFermatCurves
