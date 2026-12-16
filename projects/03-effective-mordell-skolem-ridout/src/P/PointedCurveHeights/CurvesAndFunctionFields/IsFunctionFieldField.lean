import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem isFunctionFieldField : CMFieldPropertiesBirationalCondition := by
  intro hFG indepInProof_39 hIntegrableGtMul hR F _ _ C
  have logHeightInProof_9 : IsFunctionFieldImpl F C.field := ⟨(indepInProof_39 F C).1, hIntegrableGtMul F C⟩
  have idealSpan_48 : C.forms = submoduleInProof_56 F C.field := by
    obtain ⟨e, he⟩ := (indepInProof_39 F C).2
    have hx : ∀ x : C.X,
        formsOn F (localRing x : Set C.field) = formsOn F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [forms, submoduleInProof_56, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => formsOn F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨logHeightInProof_9, idealSpan_48, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.genus).2 ⟨logHeightInProof_9, by rw [genus, idealSpan_48]⟩

end Arithmetic.SmoothCurve
