import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Set Topology

namespace Arithmetic.MilnorWood.Core.PathConnectedSpaceConnectedTheory

theorem locallyPathConnectedSpaceInProof {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {f : E → Y} (hf : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace E := by
  let _ : ChartedSpace Y E :=
    { atlas := range fun x => Classical.choose (hf x)
      chartAt := fun x => Classical.choose (hf x)
      mem_chart_source := fun x => (Classical.choose_spec (hf x)).1
      chart_mem_atlas := fun x => mem_range_self x }
  exact ChartedSpace.locallyPathConnectedSpace Y E

theorem locallyPathConnectedSpaceInProof_3 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.MvPolynomialEvalCondition) : LocallyPathConnectedSpace U.Ω := by
  have h := hU.2.2.1.isLocalHomeomorphOn
  have hpre : (U.Ω.domRestrict U.p) ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} = univ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
    exact hU.2.1 x x.2
  rw [hpre] at h
  exact locallyPathConnectedSpaceInProof (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr h)

theorem connectedComponentInIdentity_2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.IsConnectedCondition) {q : Y → X} (hq : IsCoveringMap q) {w : Y}
    (hw : q w ∈ U.Ω) {x : X} (hx : x ∈ U.Ω) :
    ∃ y, q y = x ∧ y ∈ connectedComponentIn (q ⁻¹' U.Ω) w := by
  have := locallyPathConnectedSpaceInProof_3 hU.1
  have : ConnectedSpace U.Ω := isConnected_iff_connectedSpace.mp hU.2
  have : PathConnectedSpace U.Ω := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hc : IsCoveringMap (U.Ω.restrictPreimage q) :=
    (hq.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨q w, hw⟩ : U.Ω) ⟨x, hx⟩
  obtain ⟨Γ, hΓ, hValueNonneg_44⟩ := hc.exists_path_lifts γ.toContinuousMap ⟨w, hw⟩ (by ext; simp)
  refine ⟨(Γ 1 : Y), ?_, ?_⟩
  · have h1 := congrArg Subtype.val (congrFun hΓ 1)
    simpa using h1
  · have hpc : IsPreconnected (Subtype.val '' range Γ) :=
      (isPreconnected_range Γ.continuous).image _ continuous_subtype_val.continuousOn
    have hw' : w ∈ Subtype.val '' range Γ := ⟨Γ 0, mem_range_self _, by rw [hValueNonneg_44]⟩
    have hsub : Subtype.val '' range Γ ⊆ q ⁻¹' U.Ω := by
      rintro _ ⟨a, -, rfl⟩
      exact a.2
    have := hpc.subset_connectedComponentIn hw' hsub
    exact this ⟨Γ 1, mem_range_self _, rfl⟩

theorem isClopenConnectedComponentIn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {q : Y → X} (hq : IsCoveringMap q) (w : Y) :
    IsClopen ((↑) ⁻¹' connectedComponentIn (q ⁻¹' U.Ω) w : Set (q ⁻¹' U.Ω)) := by
  have := locallyPathConnectedSpaceInProof_3 hU
  have hc : IsCoveringMap (U.Ω.restrictPreimage q) :=
    (hq.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage
  have : LocallyPathConnectedSpace (q ⁻¹' U.Ω) :=
    locallyPathConnectedSpaceInProof hc.isLocalHomeomorph
  by_cases hw : w ∈ q ⁻¹' U.Ω
  · rw [connectedComponentIn_eq_image hw, Subtype.val_injective.preimage_image]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  · rw [connectedComponentIn_eq_empty hw, preimage_empty]
    exact isClopen_empty

private theorem connectedComponentInInclusion {Y : Type} [TopologicalSpace Y] (S : Set Y)
    (e : Y ≃ₜ Y) (he : ∀ y, e y ∈ S ↔ y ∈ S) (w : Y) :
    e '' connectedComponentIn S w ⊆ connectedComponentIn S (e w) := by
  by_cases hw : w ∈ S
  · refine (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem e (mem_connectedComponentIn hw)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (he y).2 (connectedComponentIn_subset _ _ hy)
  · rw [connectedComponentIn_eq_empty hw, image_empty]
    exact empty_subset _

theorem connectedComponentInIdentity {Y : Type} [TopologicalSpace Y] (S : Set Y) (e : Y ≃ₜ Y)
    (he : ∀ y, e y ∈ S ↔ y ∈ S) (w : Y) :
    e '' connectedComponentIn S w = connectedComponentIn S (e w) := by
  refine Subset.antisymm (connectedComponentInInclusion S e he w) ?_
  intro y hy
  have heImpl : ∀ y, e.symm y ∈ S ↔ y ∈ S := fun y => by
    rw [← he (e.symm y), e.apply_symm_apply]
  have key := connectedComponentInInclusion S e.symm heImpl (e w)
  rw [e.symm_apply_apply] at key
  exact ⟨e.symm y, key ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

end Arithmetic.MilnorWood.Core.PathConnectedSpaceConnectedTheory
