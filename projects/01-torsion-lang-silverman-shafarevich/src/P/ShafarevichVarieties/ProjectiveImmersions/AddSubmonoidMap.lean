import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
import P.ShafarevichVarieties.LocalTrivialisations.TopEqAlg
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces SmoothHypersurfaces.Hodge UniformSpace
namespace ProjectiveVarieties.Hodge

theorem addSubmonoidMapInProof : ContDiffAtCondition_3 → SubmonoidModelCondition_4 → CompletionMatrixCondition → AddSubmonoidIsHomogeneousCondition → ProjectiveVarietiesCondition_36 := by
  intro ge om arrGt polynomialMvPolynomial_3 n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → addSubmonoidInProof N, ∃ (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N), (∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N), AddSubmonoidFormIsHomogeneousData d G Z' ε') →
      AddSubmonoidFormIsHomogeneousData d G Z ε := fun G => by
    by_cases h : ∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N), AddSubmonoidFormIsHomogeneousData d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@submonoidInProof_2.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε hZImpl using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (hMap_17.topEqAlg (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → addSubmonoidInProof N) →ₗ[ℂ] ProjectiveVarietiesCarrier, AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G) → ∀ ξ μ, IsHomogeneousEtaleCoordinates d G ξ (ε G) μ →
      θ ξ = ((√((K G).finrankLeMinpoly : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (inlIdentity (matrixInProof_100 (b G) ((K G).flipCondition μ))) := fun G => by
    by_cases h : AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (polynomialMvPolynomial_3.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ finiteIndexInProof μ' p q => arrGt n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v finiteIndexInProof).2 μ' q).1
    refine (hMap_17.existsSubringIsIntegralElem (fun ξ μ => IsHomogeneousEtaleCoordinates d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ finiteIndexInProof μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a finiteIndexInProof μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨hZImpl G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (hZImpl G h)⟩

end ProjectiveVarieties.Hodge
