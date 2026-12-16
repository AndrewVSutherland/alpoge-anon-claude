import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem isAlgebraicZero : BirationalCMFieldPropertiesCondition_3 := by
  intro iffInProof_3 argumentInProof_14 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := iffInProof_3 F K t ht0Impl
  obtain ⟨C, -, -, hC, -⟩ := argumentInProof_14 F K t G hK ht
  exact ⟨C, hC⟩

end Arithmetic.SmoothCurve
