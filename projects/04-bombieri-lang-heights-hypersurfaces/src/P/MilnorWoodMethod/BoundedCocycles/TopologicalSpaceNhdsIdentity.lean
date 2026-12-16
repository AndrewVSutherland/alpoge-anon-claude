import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology Bundle

namespace Arithmetic.MilnorWood.Order

variable {B G F : Type} [TopologicalSpace B] [Group G] [MulAction G F]

private def HomogeneousElimCondition (_K : B → B → G) (F : Type) : Type := B × F

private def filterInProof_51 (K : B → B → G) (p : HomogeneousElimCondition K F) : Filter (HomogeneousElimCondition K F) :=
  map (fun x' => ((x', K (p : B × F).1 x' • (p : B × F).2) : B × F)) (𝓝 (p : B × F).1)

@[instance_reducible]
private def topologicalSpaceInProof (K : B → B → G) : TopologicalSpace (HomogeneousElimCondition K F) :=
  TopologicalSpace.mkOfNhds (filterInProof_51 K)

attribute [local instance] topologicalSpaceInProof

private theorem nhdsIdentity {K : B → B → G} (hK : ArithmeticConeCondition K) (x : B) (f : F) :
    @nhds (HomogeneousElimCondition K F) _ (x, f) = map (fun x' => ((x', K x x' • f) : B × F)) (𝓝 x) := by
  refine TopologicalSpace.nhds_mkOfNhds _ _ ?_ ?_
  · rintro ⟨y, g⟩ s hs
    have h := mem_of_mem_nhds (show (fun y' => ((y', K y y' • g) : B × F)) ⁻¹' s ∈ 𝓝 y from hs)
    change ((y, K y y • g) : B × F) ∈ s at h
    rw [hK.1 y, one_smul] at h
    exact h
  · rintro ⟨y, g⟩ s hs
    change _ ∈ 𝓝 y at hs
    change ∀ᶠ y' in 𝓝 y, _ ∈ 𝓝 y'
    filter_upwards [hK.2 y, eventually_eventually_nhds.2 hs] with y' h1 h2
    filter_upwards [h1, h2] with y'' e1 e2
    change ((y'', K y' y'' • K y y' • g) : B × F) ∈ s
    rwa [smul_smul, ← e1]

private def interiorX (K : B → B → G) (x : B) : Set B :=
  interior {x' | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}

private def trivializationInProof [TopologicalSpace F] [DiscreteTopology F] {K : B → B → G}
    (hK : ArithmeticConeCondition K) (x : B) : Trivialization F (fun p : HomogeneousElimCondition K F => (p : B × F).1) where
  toFun p := ((p : B × F).1, (K x (p : B × F).1)⁻¹ • (p : B × F).2)
  invFun q := ((q.1, K x q.1 • q.2) : B × F)
  source := (fun p : HomogeneousElimCondition K F => (p : B × F).1) ⁻¹' interiorX K x
  target := interiorX K x ×ˢ univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' _ hq := hq.1
  left_inv' p _ := by
    change (((p : B × F).1, K x (p : B × F).1 • (K x (p : B × F).1)⁻¹ • (p : B × F).2) : B × F) = p
    rw [smul_inv_smul]
    rfl
  right_inv' q _ := by
    change ((q.1, (K x q.1)⁻¹ • K x q.1 • q.2) : B × F) = q
    rw [inv_smul_smul]
  open_source := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro ⟨y, g⟩ hy
    rw [nhdsIdentity hK]
    exact isOpen_interior.mem_nhds hy
  open_target := isOpen_interior.prod isOpen_univ
  continuousOn_toFun := by
    rintro ⟨y, g⟩ hy
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ y' in 𝓝 y, K x y' = K y y' * K x y :=
      interior_subset (s := {x' : B | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}) hy
    unfold ContinuousAt
    rw [nhdsIdentity hK]
    refine tendsto_map'_iff.2 ?_
    refine (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (K x y)⁻¹ • g))).congr' ?_
    filter_upwards [h1] with y' e
    change ((y', (K x y)⁻¹ • g) : B × F) = (y', (K x y')⁻¹ • K y y' • g)
    rw [e, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  continuousOn_invFun := by
    rintro ⟨y, g⟩ ⟨hy, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ y' in 𝓝 y, K x y' = K y y' * K x y :=
      interior_subset (s := {x' : B | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}) hy
    have h2 : Tendsto (fun y' => ((y', K x y' • g) : B × F)) (𝓝 y)
        (@nhds (HomogeneousElimCondition K F) _ (y, K x y • g)) := by
      rw [nhdsIdentity hK]
      refine (tendsto_map (f := fun y' => ((y', K y y' • K x y • g) : B × F))).congr' ?_
      filter_upwards [h1] with y' e
      rw [smul_smul, ← e]
    unfold ContinuousAt
    rw [nhds_prod_eq, nhds_discrete F, prod_pure]
    exact tendsto_map'_iff.2 h2
  baseSet := interiorX K x
  open_baseSet := isOpen_interior
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem isCoveringMapGt_2 {K : B → B → G} (hK : ArithmeticConeCondition K) :
    IsCoveringMap (fun p : HomogeneousElimCondition K F => (p : B × F).1) := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  exact IsCoveringMap.mk (fun p : HomogeneousElimCondition K F => (p : B × F).1) (fun _ : B => F) (trivializationInProof hK)
    fun x => mem_interior_iff_mem_nhds.2 (hK.2 x)

theorem topologicalSpaceNhdsIdentity : TopologicalSpaceMulActionCondition := by
  intro B G F _ _ _ _ K hK
  exact ⟨inferInstanceAs (TopologicalSpace (HomogeneousElimCondition K F)), isCoveringMapGt_2 hK, nhdsIdentity hK⟩

end Arithmetic.MilnorWood.Order
