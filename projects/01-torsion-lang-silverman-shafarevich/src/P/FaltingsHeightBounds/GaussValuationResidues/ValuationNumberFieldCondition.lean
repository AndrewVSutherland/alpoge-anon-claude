module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ValuationNumberFieldCondition
open NumberField
open scoped NNReal

def ValuationNumberFieldCondition_2 : Prop := RelIndexCondition_2 → IntermediateFieldFiniteDimensional_4 → NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), ArithmeticCondition_4 s v → BijectiveOfRealCondition AlgebraicClosureCarrier T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* AlgebraicClosureCarrier) (ψ' : K' →+* F),
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ IsCompositumAlgebraMapCondition a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end ValuationNumberFieldCondition
end Arithmetic.AbelianHeights.Dual
