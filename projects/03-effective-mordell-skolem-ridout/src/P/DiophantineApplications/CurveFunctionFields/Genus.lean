module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Module

section Curves
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure IntermediateFieldTrdegClosedTrdeg : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def AlgebraMapCondition_8 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def ChartAsIdealCondition (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def ValuationSubringCondition_12 (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, AlgebraMapCondition_8 F K O → ChartAsIdealCondition F K O s

def genusImpl : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | ValuationSubringCondition_12 F K s})

def valuationSubringInProof_22 : Set (ValuationSubring K) :=
  {O | AlgebraMapCondition_8 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end Curves

end Arithmetic.CurveFunctionFields
