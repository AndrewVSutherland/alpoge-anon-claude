import P.BombieriLangHeights.ExplicitHeights.NamedBound
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG
import P.EffectiveVojtaInequality.ModelProximityRelations.PrimrecNatAdd
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
import P.EffectiveVojtaInequality.TangentFormHeights.AllDegreesForm

namespace Arithmetic.AddAddOneLeAckAckMonoRightTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory Arithmetic.ExplicitHeights

theorem tendstoGtCompletion_2 : ArithmeticCondition_14 := computableCurves_2 HeightTransferImpl.liftCondition_24 HeightTransferImpl.liftCondition_19 V.BoundedDegreeImpl.ExplicitInequalitiesImpl.langCondition
  computableConst goodHGArithmeticVariants

theorem elimInProof_3 : CosSinDistCondition := computableCurves HeightTransferImpl.liftCondition_24 HeightTransferImpl.liftCondition_19 V.BoundedDegreeImpl.ExplicitInequalitiesImpl.langCondition
  computableConst hconstJumpBaseHG

theorem reduceInProof : ComputableLiftArithmeticCondition := namedBound TangentFormHeights.localResolutionDataNeZero TangentFormHeights.univCondition VojtaEffective.ClosedImpl.ackInProof_15

theorem ackBound_32 (g : ℕ) : jumpVojtaConst g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have maximalIdealIdentity_2 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (jumpLeAck_2 (G := ackInProof) (m := 13) (by norm_num) (maximalIdealIdentity_2 _ mono step) g).trans (ackBound_8 14 5 g)

end Arithmetic.AddAddOneLeAckAckMonoRightTheory
