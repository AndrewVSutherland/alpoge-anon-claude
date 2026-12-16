import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem EqnLocallyOpensToBaseData.subIdentity_314 {k F : Type} [Field k] [Field F] [Algebra k F] (D : EqnLocallyOpensToBaseData k F) :
    D.asIdealEqP = (-D).sumMax - D.sumMax := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem algebraMapPushN : PlaceConditionCondition_40 := by
  intro hdInProof hZImpl hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : evalLePow k (algebraMap k F c) = 0 := by
      ext P
      rw [valuationIdentityIdentity_4 hZImpl ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : evalLePow k a⁻¹ = -evalLePow k a := by
    ext P
    rw [valuationIdentityIdentity_4 hZImpl (inv_ne_zero ha), Finsupp.neg_apply, valuationIdentityIdentity_4 hZImpl ha, P.orderIdentity hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [EqnLocallyOpensToBaseData.subIdentity_314, ← hneg, (hdInProof k F a⁻¹ hinv).2, (hdInProof k F a hcst).2, hadj]
  ring

end Arithmetic.FunctionFieldCurves
