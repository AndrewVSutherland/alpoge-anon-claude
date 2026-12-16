module
public import P.DiophantineApplications.CurveFunctionFields.PosTraceZeroTraceReducedData
public import P.DiophantineApplications.CurveFunctionFields.MatrixRatFuncCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField

def ValuationSubringRangeCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], IntermediateFieldTrdegClosedTrdeg k K →
  ∀ x : K, (∀ O : ValuationSubring K, AlgebraMapCondition_8 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def ValuationSubringIsIntegralCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ valuationSubringInProof_23 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def CharZeroTranscendentalCondition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldTrdegClosedTrdeg k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def CharZeroGenusCondition_2 : Prop := CharZeroTranscendentalCondition_5 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldTrdegClosedTrdeg k K → 2 ≤ genusImpl k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), ValuationSubringCondition_12 k K s₁ ∧ ValuationSubringCondition_12 k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def CharZeroTranscendentalCondition_6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldTrdegClosedTrdeg k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ valuationSubringInProof_23 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def CharZeroTranscendentalCondition_8 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IntermediateFieldTrdegClosedTrdeg k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ valuationSubringInProof_26 k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def CharZeroTranscendentalCondition_14 : Prop := MatrixRatFuncCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldTrdegClosedTrdeg k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ valuationSubringInProof_23 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ valuationSubringInProof_26 k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), SubmoduleInfinitePlaceLamNormLeData k K t ω d

def CharZeroTranscendentalCondition_10 : Prop := ValuationSubringRangeCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IntermediateFieldTrdegClosedTrdeg k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    SubmoduleInfinitePlaceLamNormLeData k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), PosTraceZeroTraceReducedData k K t ω' d' l₀

end Arithmetic.CurveFunctionFields
