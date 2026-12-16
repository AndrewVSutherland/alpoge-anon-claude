import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem formHeightField : BirationalCMFieldPropertiesCondition_8 := by
  intro formHeightImpl submonoidCondition_6 birationalInProof_70 iffInProof_3 argumentInProof_14 ihxInProof_4 F _ _ C
  obtain ⟨hff, idealSpan_48, -, -⟩ := ihxInProof_4 F C
  obtain ⟨hfd, hH⟩ := (formHeightImpl F C.field).2 hff
  refine ⟨idealSpan_48 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := iffInProof_3 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := argumentInProof_14 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (birationalInProof_70 F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := submonoidCondition_6 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold SubmoduleFieldSubmoduleOfCarrier
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, genus, idealSpan_48]

end Arithmetic.SmoothCurve
