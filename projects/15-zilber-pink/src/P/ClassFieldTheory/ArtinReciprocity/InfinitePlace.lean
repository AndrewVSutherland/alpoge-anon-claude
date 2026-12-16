import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.HspanIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.MulNeZeroIdeal
import P.ClassFieldTheory.ArtinReciprocity.FinrankLocalIndex
import P.ClassFieldTheory.ArtinReciprocity.CardIdentityFiniteOrInfinite

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

theorem infinitePlaceInProof_27 (hH : NumberFieldDifferentiableCondition) : NumberFieldIsGaloisCondition :=
  hspanIntermediateField fun K M _ _ _ _ _ _ ψ hψ =>
    mulNeZeroIdeal_2 hH finrankLocalIndex (cardIdentityFiniteOrInfinite hH) K M ψ hψ

end ArtinReciprocity

end DeductionImpl
