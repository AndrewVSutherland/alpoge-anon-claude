import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply
import P.NumberFieldAbc.DenominatorBounds.Sized
import P.NumberFieldAbc.DenominatorBounds.System
import P.NumberFieldAbc.DenominatorBounds.ModelIdealCondition

section

namespace Arithmetic.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem ChainLiftValidData.at {i : ℕ} (h : ChainLiftValidData G^[99 ^ i] P) (hG : ValuationCondition G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.factorialBound_2 hij)

theorem ChainLiftValidData.next {i : ℕ} (h : ChainLiftValidData G^[99 ^ i] P) (hG : ValuationCondition G) (hi : i ≤ 99 := by norm_num) :
    ChainLiftValidData (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)

end Arithmetic.V.EffectiveForm
