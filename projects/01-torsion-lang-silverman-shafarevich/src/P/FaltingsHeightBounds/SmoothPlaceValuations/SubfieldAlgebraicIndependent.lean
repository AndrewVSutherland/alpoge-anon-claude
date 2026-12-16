module
public import P.FaltingsHeightBounds.GaussValuationResidues.Points
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def huHcard (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def subfieldResidueField (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (huHcard w '' {x ∈ S | w x ≤ 1})

def IsAlgClosedSubfieldCondition_2 : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def ValuationLetICondition : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; ContinuousOnPtsCondition (w.comap b) w t) ↔
    AlgebraicIndependent (subfieldResidueField w (Set.range b)) (huHcard w ∘ t))

def ValuationIsAlgebraicCondition : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Φ]
  (c : F →ₐ[AlgebraicClosureCarrier] Φ) (s : FieldPointAbsoluteValueStrictData) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), ValuationPlaceFrameData s (filterInProof_3 w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (huHcard w ∘ c ∘ T))) (huHcard w (c f))

def ValuationIsAlgClosedCondition : Prop := IsAlgebraicValuationCondition_3 → ConeCondition_2 → ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (s : FieldPointAbsoluteValueStrictData)
  (w : Valuation Φ ℝ≥0), AlgebraMapCondition_9 s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) (S : Ω), AlgebraMapCondition_9 s w₀ ∧ filterInProof_3 w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ LetIToAlgebraCondition_2 l w₀ ![S]

def SubfieldAlgebraicIndependent_6 : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
