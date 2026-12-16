import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def DifferentiableDedekindZetaCondition {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.CharZeroSchemeCondition then s - 1 else 1) * c.lSeriesCoeff s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
