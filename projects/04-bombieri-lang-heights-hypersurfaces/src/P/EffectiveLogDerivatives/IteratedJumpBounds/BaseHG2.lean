import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory

namespace JumpConditionCondition_6

theorem jumpBound_4 {A G' : ℕ → ℕ} (hG' : ∀ b, jump^[8] A b ≤ G' b) (b : ℕ) :
    jump^[4] (jump^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem jumpInProof_37 {G : ℕ → ℕ} (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl) (towerImpl : LamIdentityAbcStatementCondition G) :
    ChainLiftValidData (jump^[4] G) MvPolynomialCardCondition_13 := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, mapMulMulNeZeroEq, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (jump^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.valuationConditionEffectiveForm 3).powLeJump (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' jump 3 G]
      exact hG' b)
  exact levelAdjoin.liftCondition_34 monoHGHsize.mono levelAdjoin.base levelAdjoin.minpoly locInProof_2.tangent _ _ _ _
    (jumpInProof_2 h 0 top) la ta mapMulMulNeZeroEq towerImpl (jumpInProof_9 levelAdjoin h loc)

end JumpConditionCondition_6

theorem baseHG_2 (towerImpl : JumpConditionCondition_2) : JumpConditionCondition_6 := fun A base G' hG' => by
  have hA : ValuationCondition A := base.1
  have loc : ChainLiftValidData (jump^[4] A) LocalImpl := jumpInProof_4 hA base.2.2.1 4
  exact JumpConditionCondition_6.jumpInProof_37 (hA.valuationConditionEffectiveForm 4) loc (towerImpl A base _ fun _ => le_rfl) G'
    (JumpConditionCondition_6.jumpBound_4 hG')

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
