import P.VarietiesOverNumberFields.PlacesAndVarieties.BoundCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
import P.VarietiesOverNumberFields.KaehlerDifferentials.MatrixDet
import P.VarietiesOverNumberFields.KaehlerDifferentials.ExteriorPowerAlternatingMapLinear
import P.VarietiesOverNumberFields.KaehlerDifferentials.FiniteOfRankEqNatFinrank
import P.VarietiesOverNumberFields.KaehlerDifferentials.ExistsPrimitiveElementOneNeZero

namespace Arithmetic.CompleteVarieties
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting

theorem locInProof_2 : DualDualConditionExpansionData where
  wedge := matrixDet_11
  evaluation := exteriorPowerAlternatingMapLinear
  basis := finiteOfRankEqNatFinrank
  residueNeEval := existsPrimitiveElementOneNeZero
  dual := DerivationCharZeroTheory.mvPolynomialAeval
  hcardToFinset := HeightTransferImpl.liftCondition_24
  transfer := HeightTransferImpl.liftCondition_19
  sections := V.BoundedDegreeImpl.ExplicitInequalitiesImpl.langCondition
  computablePredGtPrime := computableConst

theorem explicitInequalities_8 (s : BoundCondition) : ExplicitInequalitiesImpl :=
  explicitInequalities locInProof_2 s Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.goodHGArithmeticVariants Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hconstJumpBaseHG

theorem ackBound_18 (g : ℕ) : ackInProof g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have maximalIdealIdentity_2 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, jump^[i] EffectiveLogDerivatives.ackInProof b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact maximalIdealIdentity_2 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact jumpLeAck_2 (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (ackBound_8 15 5 g)

end Arithmetic.CompleteVarieties
