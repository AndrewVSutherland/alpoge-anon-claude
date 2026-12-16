import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.InfinitePlaceIsReal

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def toFunArithmeticFunction (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)] (χ : QuotientCarrier K M m →* ℂˣ) :
    NumberFieldToFunIdealModulusData K where
  toFun := arithmeticFunction χ
  modulus := m
  infinitePlaceIsReal := infinitePlaceIsReal_4 χ
  hModulusNeBot := hm
  map_top := arithmeticFunctionEqOne χ
  map_mul := arithmeticFunctionIdentity χ
  norm_le_one := arithmeticFunctionLeOne χ
  eq_zero_iff := arithmeticFunctionIffIsCoprime χ
  map_span := arithmeticFunctionEqEmbeddingOfIs χ

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
