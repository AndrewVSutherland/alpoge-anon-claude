import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem overSpecMap : CompletionMatrixCondition → SubmonoidModelCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → ElimGtCondition → ProjectiveVarietiesMatrixCondition := by
  rintro of cardFactorial_24 valuationLtOne_3 polynomialMvPolynomial_3 finsuppAntidiagIffDegree n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G evalEqZero_3 s hs
  have h := fun t ht => hθ (G t) (valuationLtOne_3 n N k d a b J U G evalEqZero_3 t ht)
  have pj : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, overSpec_2, hEvalIdentity_4, Φ, μ', mt, arithmeticOrder_2⟩ := finsuppAntidiagIffDegree n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) evalEqZero_3 pj s hs
  obtain ⟨rk, hig⟩ := cardFactorial_24 n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).finrankLeMinpoly = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier, (K (G t)).P.OrthonormalCondition β ∧
      ∀ ξ μ, IsHomogeneousEtaleCoordinates d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (matrixInProof_100 β ((K (G t)).flipCondition μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (hEvalIdentity_4 ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, overSpec_2, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, polynomialMvPolynomial d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) evalEqZero_3 pj t (hEvalIdentity_4 ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((polynomialMvPolynomial_3.1 n N d J _ _ _ _ (pj t (hEvalIdentity_4 ht))).2.2 μ hμ).1).2.1 (arithmeticOrder_2 t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties.Hodge
