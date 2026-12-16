import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent

theorem embedsHchart : AbelianSettingCondition_3 := by
  intro ext embeds embedsSat valuationConditionIff K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, hchart, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, hLamBound_4, hφ, h0, hΛ, dirInProof_11⟩ := embeds K r (Fin n) ρ hρ T hchart G.t X
  obtain ⟨H, span, closed, hH⟩ := embedsSat K r' (Fin n') ρ' hLamBound_4 T' o e h0 ω h hΛ dirInProof_11
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.Pt R),
      (ψ' S (T'.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, hcoord⟩, hCutEqMin⟩ := valuationConditionIff K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hELeL⟩ := hH Algebraic
  refine ⟨r', n', c, ρ', ω, H, (ψ' Algebraic).symm.trans eL, hLamBound_4, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, hELeL, hcoord, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := hCutEqMin X hX
    refine ⟨n'', σ, hEqInvOfMulEqOneLeftIdentity, fun P => ?_⟩
    have hQ := (hELeL ((ψ' Algebraic).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end AbelianSetting.GrpOverSpecDomainData
