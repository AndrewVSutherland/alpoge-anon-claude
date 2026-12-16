module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GoodReduction.HformHchart

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.TopFormModelHeightOneSpectrum
open NumberField

def IsAlgebraicRangeCondition : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
  (a : L →+* AlgebraicClosureCarrier) (ψ : K →+* F), IsCompositumAlgebraMapCondition a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def TopFormModelFiniteDimensional : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : TopFormModel L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end Arithmetic.AbelianHeights.Dual.TopFormModelHeightOneSpectrum
