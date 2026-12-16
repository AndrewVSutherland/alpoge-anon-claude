import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.SiegelModularVarieties.LieNormalizers.term2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Set

theorem hDrestrictHgerm (h4 : DetMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_7) (h9Impl : LieSubmoduleSubmoduleCondition_4) : IsOpenIsConnectedCondition_5 := by
  intro g r κ _ D β 𝒳 hD hDrestrict hβ hc hX hMatrixGt_2 hgerm
  obtain ⟨w, hw, hg⟩ := hgerm
  have hm : ∀ u ∈ D, β u ∈ detEqUniv g r := fun u hu => hMatrixGt_2 ⟨u, hu, rfl⟩
  have hclImpl : ∀ X ∈ 𝒳, ∀ y ∈ detEqUniv g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (h9Impl g r 𝔩 T hN).2.2.1 y hy hyc
  have hContinuousAtIdentity_5 : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have hCStrictBound : ContinuousOn β D := fun x hx => (hContinuousAtIdentity_5 x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, hVD, hEqInProof_39⟩ := AnalyticOnNhdSumAnalyticOnNhdProdTheory.isOpenInclusion hD hCStrictBound hm hc hclImpl hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine AnalyticOnNhdSumAnalyticOnNhdProdTheory.xMembership_26 hD hDrestrict.isPreconnected hVo hVn hVD hEqInProof_39 ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ submoduleSubmodule 𝔩 T := by
    refine hclImpl _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (hContinuousAtIdentity_5 w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, hContinuousAtPi, -⟩ := h9Impl g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := hContinuousAtPi (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := h8Impl g r 𝔩 (β w') hN'
  have himgImpl : submoduleSubmodule 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [himgImpl] at hacc ⊢
  have hdetImpl : (vEqZero (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact AnalyticOnNhdSumAnalyticOnNhdProdTheory.matrixFrameMem hD hβ (vEqZero (β w')) hdetImpl hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, hk1Impl, hk2Impl⟩ := hC.rat c hc
      exact ⟨k, hk1Impl, hk2Impl⟩) hw' hC.op.2.2.2.1 hacc

end OptimalSubvarieties
