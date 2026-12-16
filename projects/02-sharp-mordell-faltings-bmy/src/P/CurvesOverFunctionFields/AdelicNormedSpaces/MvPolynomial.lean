import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

namespace Arithmetic.FunctionFieldCurves

theorem mvPolynomialInProof_396 : PlaceConditionCondition_42 := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, hNBound_6, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [logLeNatAbs] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w hNBound_6, hb'] at hw
  simp [logLeNatAbs] at hw
  linarith

end Arithmetic.FunctionFieldCurves
