import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.LocalTrivialisations.TopEqAlg
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces SmoothHypersurfaces.Hodge UniformSpace
namespace ProjectiveVarieties.Hodge
theorem arrGtSubmonoidMap : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_3 := by
  intro o n N d a J
  have om := o.IdealMvPolynomialCondition_5
  have arrGt := o.OfFunCondition
  obtain ⟨m, ⟨𝒢⟩⟩ := o.submonoidInProof n
  have h1 : ∀ G : J → addSubmonoidInProof N, ∃ (Z Y : submonoidInProof_2 n) (ε : Z.M → FlipCondition N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N) (Γ' : Z'.M → ℂ), AddSubmonoidFormIsHomogeneousData d G Z' ε' ∧ EtaleCoordinatesSourceCondition_2 a Z' Γ') → AddSubmonoidFormIsHomogeneousData d G Z ε ∧ ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N) (Γ' : Z'.M → ℂ), AddSubmonoidFormIsHomogeneousData d G Z' ε' ∧ EtaleCoordinatesSourceCondition_2 a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.uniformPointsIffValuationSubring n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : submonoidInProof_2 n := @submonoidInProof_2.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω hZImpl using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (hMap_17.topEqAlg (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → addSubmonoidInProof N) →ₗ[ℂ] ProjectiveVarietiesCarrier, AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G) ∧ ChartMvPolynomialChartAtSourceData a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, IsHomogeneousEtaleCoordinates d G ξ (ε G) μ →
      θ ξ = ((√((K G).finrankLeMinpoly : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (inlIdentity (matrixInProof_100 (b G) ((K G).flipCondition (μ ∘ π G)))) := fun G => by
    by_cases h : AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G) ∧ ChartMvPolynomialChartAtSourceData a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.submoduleZMod_5.1 n N d J G ξ _ _ h.1).2
    have c := (o.IsOpenConvexCondition n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ finiteIndexInProof μ' p q => arrGt n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v finiteIndexInProof).2 μ' q).1)
    refine (hMap_17.existsSubringIsIntegralElem (fun ξ μ => IsHomogeneousEtaleCoordinates d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ finiteIndexInProof μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t finiteIndexInProof μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(hZImpl G h).1, (hZImpl G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (hZImpl G h)⟩
end ProjectiveVarieties.Hodge
