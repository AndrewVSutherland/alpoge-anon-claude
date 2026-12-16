import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem submoduleZModCanonicalMap : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_2 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G evalEqZero_3 s hs
  have polynomialMvPolynomial_3 := o.submoduleZMod_5
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.aLeCard n N _ d a 0 J _ _ evalEqZero_3 t ht
    obtain ⟨e, γ, -, c⟩ := evalEqZero_3.canonical
    obtain ⟨Γ', q, -⟩ := o.hMap_4 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.IsOpenConvexCondition n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, overSpec_2, hEvalIdentity_4, Φ, μ', mt, arithmeticOrder_2, rtImpl⟩ := o.submonoidCondition_3 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) evalEqZero_3 pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.inrGt_2) s hs
  choose Ψ hΨ using fun t : O => o.InlIdentityReprCondition n a _ _ _ _ _ (h t (hEvalIdentity_4 t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (rtImpl t)
  have mt' := (o.hMap_51 n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (hEvalIdentity_4 ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.depCondition n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).finrankLeMinpoly = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier,
      (K (G t)).P.OrthonormalCondition β ∧ ∀ ξ μ, IsHomogeneousEtaleCoordinates d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (matrixInProof_100 β ((K (G t)).flipCondition (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (hEvalIdentity_4 ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, overSpec_2, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, polynomialMvPolynomial d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) evalEqZero_3 pj t (hEvalIdentity_4 ht) v).1
    have cbImpl : ModelCondition_3 (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (hEvalIdentity_4 ht) (μ' t v - μ)).2.1 (arithmeticOrder_2 t ht v μ hμ)
    have c := (o.OfFunCondition n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (hEvalIdentity_4 ht) μ).1 ((polynomialMvPolynomial_3.1 n N d J _ _ _ _ (pj t (hEvalIdentity_4 ht))).2.2 μ hμ).1)).2.1 cbImpl
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties.Hodge
