import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.IdealIsHomogeneous

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.W

theorem smoothHypersurfacesEffectiveForm_2 : CramerGeneratesSolutionsGlobalData → SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition → ModelCondition := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, submoduleInProof_24.hom h.cut, fun D hD => ⟨submoduleInProof_24.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => submoduleInProof_24.fEqZero_21 o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact submoduleInProof_24.existsProjectiveVarietiesSubmodule h1
  · obtain ⟨e, γ, h1, -⟩ := (o.smoothHypersurfaces_4 N n 0 0 A I g).1 0 _ (submoduleInProof_24.isHomogeneousOneOneNeZero h.smooth)
    exact submoduleInProof_24.existsProjectiveVarietiesSubmodule h1
  · rw [submoduleInProof_24.ofRealIdentity_4]
    exact h.integral k _
  · exact submoduleInProof_24.existsProjectiveVarietiesSubmodule (submoduleMatrix_10.subringSubringIffGt ψ I _ (submoduleInProof_24.isHomogeneousOneOneNeZero h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := submoduleInProof_24.valuationIdentity_4 (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact submoduleInProof_24.le hw

end ProjectiveVarieties.W
