import P.EffectiveAbelianVarieties.UniformTorsionBounds.TorsionPoints5
import P.EffectiveAbelianVarieties.ComputableUniformBounds.HasFDerivAtIdentity

set_option autoImplicit false

theorem TorsionPoints.P.mapsToIdentity : TorsionPoints.AnalyticOnNhdMapsToCondition := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K AbelianSetting.Algebraic :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : AbelianSetting.Algebraic →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := ExplicitAbelianVarieties.hasFDerivAtIdentity_2 (TorsionPoints.avImpl A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := TorsionPoints.P.NotInjectiveUncountableCountableTheory.fieldIdentity F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
