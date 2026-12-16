module
public import P.DiophantineApplications.CurveFunctionFields.Genus
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField

section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def valuationSubringInProof_23 (t : K) : Set K := {x | ∀ O : ValuationSubring K, AlgebraMapCondition_8 k K O → t ∈ O → x ∈ O}

def valuationSubringInProof_26 (t : K) : Set K := {x | ∀ O : ValuationSubring K, AlgebraMapCondition_8 k K O → t ∉ O → x ∈ O}

open Classical in
def mvPolynomialInProof_99 (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0

structure SubmoduleInfinitePlaceLamNormLeData {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ valuationSubringInProof_23 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ valuationSubringInProof_26 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))

structure PosTraceZeroTraceReducedData {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends SubmoduleInfinitePlaceLamNormLeData k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0

end Reduced

end Arithmetic.CurveFunctionFields
