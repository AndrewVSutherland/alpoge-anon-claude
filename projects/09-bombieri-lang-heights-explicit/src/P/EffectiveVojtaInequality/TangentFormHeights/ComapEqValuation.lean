import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open Height

namespace NumberFieldLogHeightCondition_17

def comapEqValuation {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem prodIdentity_117 {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (comapEqValuation u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [comapEqValuation]
  · intro t _ ht
    simp [comapEqValuation, ht]
  · simp

end NumberFieldLogHeightCondition_17

open NumberFieldLogHeightCondition_17 in
theorem prodIdentityLogHeight : NumberFieldLogHeightCondition_17 := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ comapEqValuation := by
    funext u
    exact (prodIdentity_117 z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ comapEqValuation) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
