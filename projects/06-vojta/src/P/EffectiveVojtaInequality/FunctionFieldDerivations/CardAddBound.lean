import P.EffectiveVojtaInequality.FunctionFieldDerivations.ExplicitInequalitiesCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.Variants.BelowCondition
open Arithmetic.AllDegreesForm.UniformVojtaSteps

namespace ExplicitInequalitiesCondition_4

private theorem addBound_248 {G G' : ℕ → ℕ} (hL : Arithmetic.V.EffectiveForm.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.addLeMax 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.powBoundInProof_7 n)
  exact hL.le (hG.mulLeMax h₂ h₁) (by norm_num)

end ExplicitInequalitiesCondition_4

theorem cardAddBound : ExplicitInequalitiesCondition_4 := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast ExplicitInequalitiesCondition_4.addBound_248 hL (Fintype.card μ)

end Arithmetic.Variants.BelowCondition
