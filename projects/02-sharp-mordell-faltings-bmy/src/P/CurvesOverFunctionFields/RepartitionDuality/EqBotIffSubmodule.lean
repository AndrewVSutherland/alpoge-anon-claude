import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem EqnLocallyOpensToBaseData.degreeNonneg {k F : Type} [Field k] [Field F] [Algebra k F] (D : EqnLocallyOpensToBaseData k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem eqBotIffSubmodule : PlaceConditionCondition_8 := by
  intro hD hZImpl hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra rEqZero
  rw [hI k F] at hf
  have hnn : 0 ≤ (evalLePow k f + E).asIdealEqP := by
    apply EqnLocallyOpensToBaseData.degreeNonneg
    intro P
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 hZImpl rEqZero]
    have := (hf P).resolve_left rEqZero
    omega
  rw [EqnLocallyOpensToBaseData.mLeAdd, hD k F f rEqZero] at hnn
  omega

end Arithmetic.FunctionFieldCurves
