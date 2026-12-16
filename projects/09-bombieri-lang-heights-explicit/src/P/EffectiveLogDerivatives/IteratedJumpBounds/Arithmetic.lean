import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound
import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives mvPolynomialMatrix

private theorem baseZeroAdd {A G : ℕ → ℕ} (base : ValuationConditionLocalCondition A) (k : ℕ)
    (hG : ∀ b, jump^[k] A b ≤ G b) : ExistsLiftAllPowGtLangData G :=
  base.2.1 G fun b => by
    have h := base.1.jumpLeRoot 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem liftInProof_37 {K G : ℕ → ℕ} (hK : ValuationCondition K) (hG : ∀ b, jump K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.powLeJump (by norm_num) b).trans (hG b)

theorem arithmeticInProof_259 : JumpConditionCondition → Arithmetic.V.EffectiveLogDerivatives.ValuationLiftCondition → JumpConditionCondition_12 := by
  intro all algebraicIndependentIdentity A base G' hG'
  have hK : ValuationCondition (jump^[9] A) := base.1.valuationConditionEffectiveForm 9
  have subfieldImp : ArithmeticCondition_20 (jump^[9] A) := all A base _ fun _ => le_rfl
  have hJumpEqBase : ExistsLiftAllPowGtLangData (jump^[9] A) := baseZeroAdd base 9 fun _ => le_rfl
  have hJumpIdentity_7 : ExistsLiftAllPowGtLangData (jump^[9] A)^[99] :=
    baseZeroAdd base 9 fun b => by
      have h := hK.powLeSize (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have hJumpIdentity_6 : MvPolynomialCardCondition_24 (jump^[9] A)^[99] :=
    WronskianSimpleTheory.levelAdjoin.quot _ _ ⟨hK, fun _ => le_rfl⟩ hJumpEqBase.existsLift.2.2.1 subfieldImp.1
  have lift : Lift (jump^[9] A)^[99] G' := liftInProof_37 hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact algebraicIndependentIdentity Arithmetic.V.valuationInProof.hzeroSingle _ _ lift hJumpIdentity_6 hJumpIdentity_7.maximalIdealEqLog hJumpIdentity_7.mvPolynomialInProof_49

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
