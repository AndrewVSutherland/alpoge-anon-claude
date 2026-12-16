module
public import P.DiophantineApplications.CurveFunctionFields.PosTraceZeroTraceReducedData

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def ValuationCondition_13 (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def ArithmeticHeightTransferCondition (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  AlgebraMapCondition_8 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def SubmoduleSpanCondition_27 (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def valuationSubringInProof_41 (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, ArithmeticHeightTransferCondition k K t P O → x ∈ O}

end Local

end Arithmetic.CurveFunctionFields
