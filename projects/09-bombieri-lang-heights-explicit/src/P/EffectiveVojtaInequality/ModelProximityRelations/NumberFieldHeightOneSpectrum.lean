module
public import P.EffectiveVojtaInequality.ModelProximityRelations.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField IsDedekindDomain

theorem numberFieldHeightOneSpectrum_2 : NumberFieldFinitePlaceCondition_10 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have hvImpl : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero hvImpl).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow, NNReal.coe_natCast]

end Arithmetic.V.FinitePlaceCoreTheory
