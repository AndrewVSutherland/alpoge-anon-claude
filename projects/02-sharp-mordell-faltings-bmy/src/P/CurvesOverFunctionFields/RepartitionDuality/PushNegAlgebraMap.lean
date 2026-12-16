import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem pushNegAlgebraMap : PlaceConditionCondition_25 := by
  intro hZImpl hM hA hC hR k F _ _ _ _ a ha
  by_contra hNeInProof
  push_neg at hNeInProof
  have ha0 : a ≠ 0 := fun h => hNeInProof 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hNeInProof c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := hZImpl k F a⁻¹ hinv
  rw [P.orderIdentity hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end Arithmetic.FunctionFieldCurves
