import P.CurvesOverFunctionFields.RiemannRoch.SubZeroSubSelf

namespace Arithmetic.FunctionFieldCurves

theorem subZeroUnfold : PlaceConditionCondition_28 := by
  intro hR1 hIntegrableOnEqBy injectiveAlgebraMap_26 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [hIntegrableOnEqBy k F Φ 0, sub_zero, finrankEqOne_2 hN hI hC] at h0
  have hd : (0 : EqnLocallyOpensToBaseData k F).asIdealEqP = 0 := by unfold EqnLocallyOpensToBaseData.asIdealEqP; simp
  rw [hd] at h0
  have hg : (genusImpl k F : ℤ) = γ := by
    unfold genusImpl
    rw [injectiveAlgebraMap_26 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [hIntegrableOnEqBy k F Φ E] at hE
  rw [hg]
  exact hE

end Arithmetic.FunctionFieldCurves
