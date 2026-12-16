import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst
import P.ArithmeticVariants.EffectiveNumberFieldBounds.AevalElimGt
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst

namespace Corollaries.ModelValuationSubringFieldAdjoinData
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

noncomputable def jumpArithmetic_2 : ℕ → ℕ := jump Arithmetic.VojtaEffective.vojtaConst

theorem computableJumpArithmetic : Computable jumpArithmetic_2 :=
  computableConst _ VojtaEffective.computableVojtaConst.1

theorem valuationConditionVojtaConst : ValuationCondition Arithmetic.VojtaEffective.vojtaConst := by
  have base := (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1
  have step : ∀ i, ValuationCondition (jump^[i] (baseBound E.constantZero blockSize)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (iterateSuccPos _ ih).2.2.1
  exact step 7

theorem jumpArithmetic : CorollariesCondition_4 jumpArithmetic_2 := by
  have hVojtaEffectiveIdentity : ClosedConditionDimCondition 1 VojtaEffective.vojtaConst jumpArithmetic_2 :=
    ⟨valuationConditionVojtaConst, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : MvPolynomialCardCondition_4 VojtaEffective.vojtaConst fun g d => VojtaEffective.vojtaConst (g + d) := by
    have h := VojtaEffective.vojtaConstInProof
    unfold atSum at h
    exact h
  exact (aevalElimGt hVojtaEffectiveIdentity).1 frames

end Corollaries.ModelValuationSubringFieldAdjoinData
