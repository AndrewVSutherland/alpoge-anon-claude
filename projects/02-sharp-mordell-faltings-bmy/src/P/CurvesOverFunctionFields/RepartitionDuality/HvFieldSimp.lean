import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem hvFieldSimp : PlaceConditionCondition_16 := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 ht0Impl hvInProof hu hvImpl hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu hvImpl ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 ht0Impl
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases hvInProof P with h | h
    · have hv0Impl : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.valuationIdentityIdentity_2 hM (neg_ne_zero.mpr hv0Impl) hs0, P.valuationIdentityIdentity_6 hM]
      have := (hvImpl P).resolve_left hv0Impl
      omega
    · rw [P.valuationIdentityIdentity_2 hM hu0 ht0Impl]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end Arithmetic.FunctionFieldCurves
