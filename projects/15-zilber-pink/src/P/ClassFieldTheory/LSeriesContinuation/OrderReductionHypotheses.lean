import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.DiscrIdentity
import P.ClassFieldTheory.LSeriesContinuation.NormBound3
import P.ClassFieldTheory.LSeriesContinuation.Deduction
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceNormBound

namespace DeductionImpl

theorem orderReductionHypotheses_2 (h₁ : NeZeroDirichletCharacterCondition) (h₂ : NumberFieldDifferentiableCondition_3) : OrderReductionHypotheses :=
  ⟨h₁, h₂, discrIdentity, normBoundInProof_14, deductionInProof_3, infinitePlaceNormBound⟩

end DeductionImpl
