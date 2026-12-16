import P.TranscendenceValuations.CartierOperators.PerfectFieldValuation
import P.TranscendenceValuations.CartierOperators.AddSubmonoidMon
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP

theorem differentiableAtEqToP : DetCondition_2 := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC hJImpl
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * arithmeticEqMvPolynomial D h) / arithmeticEqMvPolynomial D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * arithmeticEqMvPolynomial D h) / arithmeticEqMvPolynomial D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff hJImpl]
    exact DetUpdateRowAddModEqSubModTheory.matrixIdentity_598 hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨DetUpdateRowAddModEqSubModTheory.genMembership_3 hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ hJImpl]⟩

end UniformBoundedness.ReductionModP
