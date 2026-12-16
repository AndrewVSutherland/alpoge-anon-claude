import P.NumberFieldAbc.DenominatorBounds.CutOutInWeight
import P.NumberFieldAbc.DenominatorBounds.Sized
import P.NumberFieldAbc.DenominatorBounds.System
import P.NumberFieldAbc.DenominatorBounds.NumberFieldLogCondition
import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLiftCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open Arithmetic.V Arithmetic.AllDegreesForm NumberField

namespace ValuationConditionBaseBoundCondition

theorem mulLeMulOfNonnegRightCastLe_2 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : ArithmeticAllDegreesFormCondition_6 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : ArithmeticAllDegreesFormCondition_6 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (modularFormCard.valueNonneg_7 _)).trans ((h2 i).1.2 a)

end ValuationConditionBaseBoundCondition

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
