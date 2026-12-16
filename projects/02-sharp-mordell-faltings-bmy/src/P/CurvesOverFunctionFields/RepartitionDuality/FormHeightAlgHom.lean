import P.CurvesOverFunctionFields.RepartitionDuality.DataAt

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open IntermediateField FieldOfModuli ExtendScalarsAdjoinMapTheory

theorem formHeightAlgHom : ArithmeticPointsCondition := by
  intro hK hV isLocalRingResidue_5 g hg Ω F _ _ _ _ hG
  have := hG.aevalEqAlgebraMap
  have := hG.aevalEqAlgebraMap.isAlgClosedInProof
  have formHeightImpl := isLocalRingResidue_5 g hg Ω F hG
  have hidImpl : AlgebraMapSubmoduleCondition (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    rangeEqIntermediateField _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, formHeightImpl.1, ?_,
    valuationEqPow hK formHeightImpl.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : AlgebraMapSubmoduleCondition σ.toAlgHom.toRingHom (j : F →+* F) :=
      rangeEqIntermediateField _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j hidImpl hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.aevalEqAlgebraMap.heightOneSpectrumEqAsIdeal
    obtain ⟨D, hD⟩ := hK.aevalEqAlgebraMap.frameCondition Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.subringCondition_5 Ω F X (hG.genusIdentity ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ hidImpl X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) := formHeightImpl.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) ≤
        (adjoin Ω (existsMvPolynomialAeval_3 Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end Arithmetic.FunctionFieldCurves.PointsImpl
