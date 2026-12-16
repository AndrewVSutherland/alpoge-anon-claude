import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem finrankEqOne_2 (hN : PlaceAlgebraMapCondition_2) (hI : PlaceCondition_2) (hC : PlaceValuationIdentityCondition_3) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IrreducibleSubmoduleCondition k F] : Module.finrank k (pImpl k (0 : EqnLocallyOpensToBaseData k F)) = 1 := by
  have h : pImpl k (0 : EqnLocallyOpensToBaseData k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := algebraMapMembership_4 hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem subZeroSubSelf : PlaceConditionCondition_21 := by
  intro hCardLeR hN hI hL hC k F _ _ _ _ Φ
  have h0 := hCardLeR k F Φ 0
  have hK := hCardLeR k F Φ Φ.K
  rw [sub_zero, finrankEqOne_2 hN hI hC] at h0
  rw [sub_self, finrankEqOne_2 hN hI hC] at hK
  have hd : (0 : EqnLocallyOpensToBaseData k F).asIdealEqP = 0 := by unfold EqnLocallyOpensToBaseData.asIdealEqP; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end Arithmetic.FunctionFieldCurves
