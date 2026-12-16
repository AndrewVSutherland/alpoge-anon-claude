import P.ShafarevichVarieties.CompactComplexManifolds.Regular

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

namespace HasDerivAtCondition_2
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem fderivFderivEqEq {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.contDiffAtInProof f y = G.contDiffAtInProof g y := by
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec, h.fderiv_eq]

theorem zModIdentity_50 (y : E n) : G.contDiffAtInProof (fun _ => 0) y = 0 := by
  simp [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec]

theorem isOpenMemTarget {M : Type} [TopologicalSpace M] (c : EtaleCoordinates n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end HasDerivAtCondition_2

open HasDerivAtCondition_2 in
theorem computableMap_2 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := hC n Z
  have continuousLinearMapInProof : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have subgroupInProof_2 : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have smImpl : ∀ x : Z.M, SourceChartAtCondition_2 (chartAt (E n) x) := fun x => (c1 _ (Z.differentiableAtGtTop x)).1
  have b : ∀ (u : Z.M → V) x (c : EtaleCoordinates n Z.M), SourceChartAtCondition_2 c → x ∈ c.source → u x = G.Γ (chartAtInProof c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [NormedAddCommGroupNormedSpaceCond.rep, continuousLinearMapInProof, (c3Impl c hc _ (c.map_source hx)).1, subgroupInProof_2, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : EtaleCoordinates n Z.M), SourceChartAtCondition_2 c → x ∈ c.source → SourceChartAtCondition_2 c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (algebraicIndependentEqZero c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [NormedAddCommGroupNormedSpaceCond.rep, NormedAddCommGroupNormedSpaceCond.rep, continuousLinearMapInProof, (ofNatCond c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have aevalMemSubmodule_2 : ∀ (u : Z.M → V) x (c c' : EtaleCoordinates n Z.M), SourceChartAtCondition_2 c → x ∈ c.source → SourceChartAtCondition_2 c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.contDiffAtInProof (G.rep u c) (c x) = G.Γ (algebraicIndependentEqZero c c' (c x)) (G.contDiffAtInProof (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [isOpenMemTarget c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (ofNatCond c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [fderivFderivEqEq G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, SourceChartAtCondition_2 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (aevalMemSubmodule_2 u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → SourceContDiffAtCondition_2 (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.differentiableAtGtTop x, mem_chart_source _ x, ?_⟩
    filter_upwards [isOpenMemTarget _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (smImpl x) z hz.1
  have three : ∀ u : Z.M → V, SourceContDiffAtCondition_2 (G.rep u) → ∀ c, SourceChartAtCondition_2 c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrixInProof_35 u) c y = G.contDiffAtInProof (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (aevalMemSubmodule_2 u (c.symm y) c _ hc (c.map_target hy) (smImpl _) (mem_chart_source _ _)
      (ha _ (smImpl _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, smImpl x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [NormedAddCommGroupNormedSpaceCond.rep, (c2 x).1, subgroupInProof_2, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.E1Impl n V G _ _ (three u h _ (smImpl x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [isOpenMemTarget _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (smImpl x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [NormedAddCommGroupNormedSpaceCond.rep, NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, continuousLinearMapInProof, (c3Impl c hc y hy).2.1, subgroupInProof_2]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [isOpenMemTarget c hx univ_mem] with z hz
      exact r z hz.1
    have hclImpl : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := hclImpl.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [isOpenMemTarget _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_notMem hs]
      rw [NormedAddCommGroupNormedSpaceCond.rep, this, map_zero]
    have leCiSupBddAboveRangeLe : SourceContDiffAtCondition_2 (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, smImpl x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨leCiSupBddAboveRangeLe, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.matrixInProof_35 (G.ext c f)) x c hc hx, (three _ leCiSupBddAboveRangeLe c hc _ (c.map_source hx)).2, fderivFderivEqEq G (r' x hx), NormedAddCommGroupNormedSpaceCond.ext,
        Set.indicator_of_mem hx]
    · rw [NormedAddCommGroupNormedSpaceCond.matrixInProof_35, fderivFderivEqEq G (z x hx), zModIdentity_50, NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_notMem hx]

end ProjectiveVarieties.Hodge
