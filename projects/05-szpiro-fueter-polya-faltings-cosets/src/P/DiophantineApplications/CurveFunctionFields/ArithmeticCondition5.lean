module
public import P.DiophantineApplications.CurveFunctionFields.TowerConditionTowerCondition

@[expose] public section

namespace Arithmetic.Deduction.RationalValues

theorem arithmeticCondition_108 : ArithmeticCondition_454 := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, powerSeriesCoeff_13, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (powerSeriesCoeff_13 g hg)), False.elim⟩).1

end Arithmetic.Deduction.RationalValues
