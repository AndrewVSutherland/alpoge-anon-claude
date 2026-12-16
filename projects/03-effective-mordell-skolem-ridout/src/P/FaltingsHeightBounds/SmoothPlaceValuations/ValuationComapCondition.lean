module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldAlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.FilterCondition_5
open Dual
open scoped NNReal

def SubfieldAlgebraicIndependent_5 : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def ValuationComapCondition_5 : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra AlgebraicClosureCarrier Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → SubringClosureCondition (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → ValuationFilterCondition_2.huHcard w (l x) ∈ Subfield.closure (ValuationFilterCondition_2.huHcard w '' (l '' S))

end Arithmetic.AbelianHeights.SmoothPlaces.FilterCondition_5
