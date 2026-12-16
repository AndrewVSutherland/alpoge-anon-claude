import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville
set_option autoImplicit false

namespace SmoothHypersurfaces.Hodge
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem injMapEqZeroIffMap : BijectiveInlIdentityCondition → AddSubmonoidCoeffCondition → NormedAddCommGroupInnerProduct_7 → MatrixIsNilpotentCondition_2 → AddSubmonoidMatrixCondition_2 → AddSubmonoidMatrixCondition → AddSubmonoidMatrixCondition_4 := by
  intro polynomialMvPolynomial_3 _ gp notBallCountable hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := notBallCountable r
  have inj := (polynomialMvPolynomial_3 r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff inlIdentity inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ hContainsSpecialLinearEqMono smImpl subgroupInProof_126 elimGt pos
  have pos' : 0 < matrixGram fun a => inlIdentity (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => inlIdentity (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => inlIdentity (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (inlIdentity ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (subgroupInProof_126 a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, inlIdentity (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => inlIdentity (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ hContainsSpecialLinearEqMono smImpl subgroupInProof_126 elimGt pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨hContainsSpecialLinearEqMono.2.self_of_nhds, smImpl⟩ hω

end SmoothHypersurfaces.Hodge
