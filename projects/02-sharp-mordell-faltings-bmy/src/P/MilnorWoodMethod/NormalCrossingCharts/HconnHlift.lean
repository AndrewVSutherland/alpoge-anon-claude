import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space)

variable {n : ℕ}

private theorem continuousOnIdentity_2 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space n)} (hO : Convex ℝ O) {f : Space n → B}
    (hf : ContinuousOn f O) (hfsImpl : MapsTo f O s) {isOfFinOrderInProof_8 : Space n} (h₀ : isOfFinOrderInProof_8 ∈ O) {e₀ : E} (he : p e₀ = f isOfFinOrderInProof_8) :
    ∃ g : Space n → E, ContinuousOn g O ∧ g isOfFinOrderInProof_8 = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨isOfFinOrderInProof_8, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨isOfFinOrderInProof_8, h₀⟩) he (fun a => hfsImpl a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem eqOnInProof_8 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space n)} (hO : Convex ℝ O) {g₁ g₂ : Space n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : Space n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem hconnHlift : ModelConditionCondition_26 := by
  intro hconn n d e X X' _ _ V y π O ι Y isOfFinOrderInProof_8 z₀ hcov hlift hO hconv circleMapInProof_4 hY hconnHlift_2 isPrimitiveRoot_16 weierstrassCurve_32 hz₀
  obtain ⟨E, κ, hκ, flatVleft_3, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have hO' : IsOpen O' := circleMapInProof_4.1
  have hDomRestrict : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => weierstrassCurve_32 (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : isOfFinOrderInProof_8 ∈ O' := ⟨isPrimitiveRoot_16, weierstrassCurve_32⟩
  have hSubEqHydef : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (hconnHlift_2 ζ h.1).2 h.2
  obtain ⟨Ŷ, hCoveringHconv_2, hCoveringHconv, hCoveringHconv_3⟩ := continuousOnIdentity_2 E.covering hconv hY (fun ζ hζ => (hconnHlift_2 ζ hζ).1) isPrimitiveRoot_16
    (e₀ := κ z₀) (by rw [flatVleft_3, hz₀, hSubEqHydef isOfFinOrderInProof_8 h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : Space n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, hIsIntegralEqPolynomial⟩ := Metric.isOpen_iff.1 hO' ζ₁ hζ₁
    refine ⟨r, hr, hIsIntegralEqPolynomial, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, cardInProof_127, hPowIdentity_13, hσ⟩ := continuousOnIdentity_2 hcov.1 (convex_ball ζ₁ r) (circleMapInProof_4.2.1.mono hIsIntegralEqPolynomial)
      (fun ζ hζ => (circleMapInProof_4.2.2 ζ (hIsIntegralEqPolynomial hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine eqOnInProof_8 E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn cardInProof_127)
        (hCoveringHconv_2.mono (hIsIntegralEqPolynomial.trans hDomRestrict)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [hPowIdentity_13, hκ₂])
      · rw [flatVleft_3, hσ ζ hζ, ← hSubEqHydef ζ (hIsIntegralEqPolynomial hζ)]
        exact (hconnHlift_2 ζ (hDomRestrict (hIsIntegralEqPolynomial hζ))).1
      · rw [flatVleft_3, hσ ζ hζ, hCoveringHconv_3 ζ (hDomRestrict (hIsIntegralEqPolynomial hζ)), hSubEqHydef ζ (hIsIntegralEqPolynomial hζ)]
    exact ⟨σ, cardInProof_127, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have hValueNonneg_35 : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have hSO : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨isOfFinOrderInProof_8, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := hValueNonneg_35 isOfFinOrderInProof_8 h₀'
      exact h ⟨isOfFinOrderInProof_8, mem_ball_self hr, z₀, hz₀, hCoveringHconv.symm⟩
    · rintro ζ ⟨hclImpl, hζ⟩
      obtain ⟨r, hr, h⟩ := hValueNonneg_35 ζ hζ
      obtain ⟨ζ₂, hMetricMemClosureIff, hζ₂⟩ := Metric.mem_closure_iff.1 hclImpl r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset hMetricMemClosureIff⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (hSO h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : Space n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have hCardLeG : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, hIsIntegralEqPolynomial, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, cardInProof_127, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have logHeightLeFinrank : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (hIsIntegralEqPolynomial hζ)).1 (hτ ζ (hIsIntegralEqPolynomial hζ)).2
    exact ((cardInProof_127.continuousAt (ball_mem_nhds ζ₁ hr)).congr logHeightLeFinrank).continuousWithinAt
  refine ⟨τ, ⟨hO', hCardLeG, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have hDomRestrict_3 := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [hDomRestrict_3]
      exact (circleMapInProof_4.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [hDomRestrict_3]
      exact (circleMapInProof_4.2.2 ξ hξ).2
  · exact huniq isOfFinOrderInProof_8 _ _ (hτ isOfFinOrderInProof_8 h₀').1 (hτ isOfFinOrderInProof_8 h₀').2 hz₀ hCoveringHconv.symm

end Arithmetic.MilnorWood.CoversAndRothBounds
