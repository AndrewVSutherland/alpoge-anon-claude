import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
namespace IdealMvPolynomialCondition_2
variable {n : ℕ} {Y Z Y₀ Z₀ : submonoidInProof_2 n}

theorem sourceIff_2 {Φ : Z₀.M ≃ₜ Z.M} {c : EtaleCoordinates n Z.M} {x : Z₀.M} : x ∈ (pNeNatDegree_2 Φ c).source ↔ Φ x ∈ c.source := by
  simp [pNeNatDegree_2]
theorem etaleCoordinatesMvPolynomialEq (Φ : Z₀.M ≃ₜ Z.M) (c : EtaleCoordinates n Z.M) (x : Z₀.M) : pNeNatDegree_2 Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : EtaleCoordinates n Y.M} {c : EtaleCoordinates n Z.M} (u : mvPolynomialInProof_6 π c' c) : mvPolynomialInProof_6 π₀ (pNeNatDegree_2 Ψ c') (pNeNatDegree_2 Φ c) := fun y hy => by
  have := u _ (sourceIff_2.1 hy)
  rw [h] at this
  exact ⟨sourceIff_2.2 this.1, this.2⟩
theorem unfoldEtaleCoordinatesEq (C : ContinuousSurjectiveCondition) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (comapIffValuation : ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω)
    {c' : EtaleCoordinates n Y.M} {c : EtaleCoordinates n Z.M} (u : mvPolynomialInProof_6 π c' c) {z : E n} (hz : z ∈ c'.target) : pullToP Y.g c' z = pullToP Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω comapIffValuation).2.2.2.1 c' c u).2.1 z hz
  unfold pullToP
  rw [comapIffValuation.g, e, t]
theorem contDiffAtIdentity (C : ContinuousSurjectiveCondition) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (comapIffValuation : ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω)
    {c' : EtaleCoordinates n Y.M} {c : EtaleCoordinates n Z.M} (u : mvPolynomialInProof_6 π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : ContDiffAtCondition (pullToP Z.g c) θ (c (π y))) : ContDiffAtCondition (pullToP Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold ContDiffAtCondition at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z primrecGtEncode hz
  rw [unfoldEtaleCoordinatesEq C comapIffValuation u hz]
  exact primrecGtEncode

theorem comapBound (C : ContinuousSurjectiveCondition) : SubmonoidConditionSubmonoidCondition_2 := by
  intro n a Z Γ Y π Ω comapIffValuation Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ withReducibleInProof_8 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω comapIffValuation
  obtain ⟨-, -, hExpNeZeroDistinct, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ withReducibleInProof_8
  refine ⟨fun b z => (L₀ _ _ (up h (comapIffValuation.chartImpl z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, realInProof_3, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨tagInProof_10, n₀, u₀⟩ := hExpNeZeroDistinct c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨tagInProof_10, c', realInProof_3, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, contDiffAtIdentity C withReducibleInProof_8 u₀ n₀ p₀, contDiffAtIdentity C comapIffValuation u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := tagInProof_10.open_target.mem_nhds (tagInProof_10.map_source n₀)
    have t : Tendsto (fun z => Ψ (tagInProof_10.symm z)) (𝓝 (tagInProof_10 y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (tagInProof_10.tendsto_symm n₀)
    have e : (pNeNatDegree_2 Ψ c' ∘ tagInProof_10.symm) =ᶠ[𝓝 (tagInProof_10 y)] (pNeNatDegree_2 Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (tagInProof_10.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz ez
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have e3Impl : toPEtaleCoordinates (η ∘ π₀) tagInProof_10 z = toPEtaleCoordinates η c₀ z := by
      unfold toPEtaleCoordinates
      rw [Function.comp_apply, e1, e2]
    have e4 : c' (Ψ (tagInProof_10.symm z)) = c (Φ (c₀.symm z)) := ez.self_of_nhds
    have e5 : algebraicIndependentEqZero tagInProof_10 (pNeNatDegree_2 Ψ c') z = algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) z := ez.fderiv_eq
    rw [e3Impl, e4, e5]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (sourceIff_2.2 n₁) l₀⟩
end IdealMvPolynomialCondition_2

theorem comapBoundMap : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_2 := fun _ C => IdealMvPolynomialCondition_2.comapBound C

end ProjectiveVarieties.Hodge
