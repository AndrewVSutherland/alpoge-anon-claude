import P.EffectiveAbelianVarieties.UniformTorsionBounds.GeometricPoint

set_option autoImplicit false

open AbelianSetting NumberField ComplexEmbedding

theorem TorsionPoints.P.aMemSubmodule : TorsionPoints.CMFieldProperties := by
  unfold TorsionPoints.CMFieldProperties TorsionPoints.IsCM
  refine ⟨fun ζ hζ => ⟨ζ⁻¹, fun e => ?_⟩, fun F _ hF x hx => ?_⟩
  · obtain ⟨n, hn, hpowImpl⟩ := hζ.exists_pow_eq_one
    have h1 : ‖e ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hpowImpl, map_one]) hn.ne'
    rw [map_inv₀]
    exact Complex.inv_eq_conj h1
  · rcases hF with hF | hF
    · refine ⟨x, fun e => ?_⟩
      have hr := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F Algebraic))
      have h' : e x = ((hr.embedding ⟨x, hx⟩ : ℝ) : ℂ) := (hr.coe_embedding_apply ⟨x, hx⟩).symm
      first
        | rw [h', Complex.conj_ofReal]
        | (rw [h']; simp)
    · refine ⟨(IsCMField.complexConj F ⟨x, hx⟩ : Algebraic), fun e => ?_⟩
      have h := IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩
      first
        | exact h
        | simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h
