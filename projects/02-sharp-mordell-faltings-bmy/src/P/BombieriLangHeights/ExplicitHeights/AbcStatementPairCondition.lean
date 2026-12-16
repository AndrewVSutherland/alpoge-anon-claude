import P.BombieriLangHeights.ExplicitHeights.LinearIndependentIdentity
import P.BombieriLangHeights.ExplicitHeights.LeRflExistsMax
import P.BombieriLangHeights.ExplicitHeights.AlgebraicIndependentSized
import P.BombieriLangHeights.ExplicitHeights.HqAeval
import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg
import P.BombieriLangHeights.ExplicitHeights.HGGHmono
import P.BombieriLangHeights.ExplicitHeights.HGGHcard
import P.BombieriLangHeights.ExplicitHeights.HcountDiscr
import P.BombieriLangHeights.ExplicitHeights.ExceptionalDistinctOneNeZero2
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG
import P.VarietiesOverNumberFields.KaehlerDifferentials.HspanHprimHrank

namespace Arithmetic.AddAddOneLeAckFactorTheory
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CharZeroIntermediateFieldCondition_4 Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

theorem locInProof_2 : CharZeroIntermediateFieldCondition_4.DualDualConditionExpansionData where
  pole := DerivationCharZeroTheory.injectiveAeval
  dual := DerivationCharZeroTheory.mvPolynomialAeval
  ext := DerivationCharZeroTheory.intermediateFieldAdjoin
  hcardToFinset := HeightTransferImpl.liftCondition_24
  root := HeightTransferImpl.liftCondition_14
  minpoly := HeightTransferImpl.liftCondition_37
  factor := HeightTransferImpl.liftCondition_39
  isAlgebraicAdjoin := HeightTransferImpl.liftCondition_40 SpaceAnalyticAtCondition.strictValuation SpaceAnalyticAtCondition.valuationMapMul SpaceAnalyticAtCondition.derivationEqn
  computablePredGtPrime := computableConst

theorem jumpLeAck_4 (i g : ℕ) : jump^[i] ackInProof g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have maximalIdealIdentity_2 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, jump^[i] ackInProof b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact maximalIdealIdentity_2 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact jumpLeAck_2 (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (ackBound_8 _ 5 g)

theorem ackBound_43 (g : ℕ) : effectiveFormJump_4 g ≤ ack 17 (g + 5) := jumpLeAck_4 3 g

theorem ackBound_52 (g : ℕ) : effectiveFormJump_7 g ≤ ack 18 (g + 5) := by
  have h := jumpLeAck_4 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open ExplicitHeights in
theorem explicitInequalities_5 (s : BirationalData) : CharZeroIntermediateFieldCondition_4.ExplicitInequalitiesImpl ∧ ComputableCondition_79 :=
  have l := linearIndependentIdentity HeightTransferImpl.liftCondition_24 HeightTransferImpl.liftCondition_19 V.BoundedDegreeImpl.ExplicitInequalitiesImpl.langCondition computableConst
    leRflExistsMax algebraicIndependentSized hqAeval hgHgg hGGHmono hGGHcard_4 hcountDiscr
  have h := explicitInequalities locInProof_2 s (l.1 goodHGArithmeticVariants) (l.2 hconstJumpBaseHG) goodHGArithmeticVariants hconstJumpBaseHG
  ⟨h, computableCondition_87 goodHGArithmeticVariants hconstJumpBaseHG h⟩

theorem abcStatementPairCondition_4 (h : CharZeroIntermediateFieldCondition_4.ExplicitInequalitiesImpl) : AbcStatement.PairCondition_4 ∧ AbcStatement.PairCondition_3 ∧ AbcStatement.PairAlgebraicIndependentCondition_3 :=
  ⟨pairCondition_5 _ h.1.2.2.1, pairCondition_7 _ h.2.2.1, exceptionalDistinctOneNeZero _ h.1.2.2.2⟩

end Arithmetic.AddAddOneLeAckFactorTheory
