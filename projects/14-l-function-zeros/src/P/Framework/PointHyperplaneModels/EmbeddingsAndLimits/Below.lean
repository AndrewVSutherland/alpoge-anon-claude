module

public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction

variable {K : Type} [Field K]
structure BelowInProof (W : GaussianGeometry K) where
  M : FiniteMassSubmoduleSystem.{0} K
  φ : M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem
  comapBound : FiniteMassSubmoduleSystem.SubAppCondition φ
  F : PartitionPath MixedAlphabetIndex → M.F
  map_F : ∀ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → FiniteMassSubmoduleSystem.mapFiltration φ (comapBound Unit) (F x) = W.F x
  act : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace BelowInProof
variable {W : GaussianGeometry K} (b : BelowInProof W)
theorem appEqStep {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem injectiveRingHom : Function.Injective (FiniteMassSubmoduleSystem.mapFiltration b.φ (b.comapBound Unit)) :=
  (FiniteMassSubmoduleSystem.isometryCone _ _).injective
theorem eNNRealLeMetric : b.M.mass = 1 := b.comapBound.eNNRealLeMetric.symm.trans W.mass
theorem actEqMove (g : renamingGroup MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (a : ℝ) (h : x.IsFinitelySupportedFiltration) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  FiniteMassSubmoduleSystem.SubAppCondition.injectiveAlgebraMap b.comapBound <| by
    rw [b.map_act, b.appEqStep h, W.act_step_eq_step_move g x a h, b.appEqStep (aevalIffImpMap.move h g.2)]
theorem stepComapBound {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (h' : x'.IsFinitelySupportedFiltration) (a a' : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FiniteMassSubmoduleSystem.rank (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.appEqStep h, ← b.appEqStep h', ← SubmoduleSystem.Hom.appIdentity, b.comapBound]
theorem differentialEqAevalAeval : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration b.F := fun I x x' hx hx' => by
  simpa only [b.stepComapBound hx hx'] using W.chain I x x' hx hx'
theorem subEqSubmoduleSystem (x x' : PartitionPath MixedAlphabetIndex) (h : x.IsFinitelySupportedFiltration) (h' : x'.IsFinitelySupportedFiltration) : ∃ p q r, ∀ a a',
    FiniteMassSubmoduleSystem.rank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariateGaussianTail p q r a a' := by
  simpa only [b.stepComapBound h h'] using W.normal x x' h h'
theorem evalIff (ξ : ℝ≥0) (x : PartitionPath MixedAlphabetIndex) (hξ : ξ ≠ 0) (h : x.IsFinitelySupportedFiltration) :
    b.F (x.dilate ξ) = ξ • b.F x := b.injectiveRingHom <| by
  rw [b.map_F _ (aevalIffImpMap.scale h (NNReal.coe_pos.2 hξ.bot_lt)), FiniteMassSubmoduleSystem.coneIdentity_2,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.injectiveRingHom <| by
  rw [FiniteMassSubmoduleSystem.coneIdentity, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (h : x.IsFiltrationOn I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (PartitionPath.F (coordinatePartition I))) ⊞₂ b.F x := b.injectiveRingHom <| by
  rw [FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity_2, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩, W.lift ϱ I x h]
theorem distIdentity_42 {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (h' : x'.IsFinitelySupportedFiltration) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FiniteMassSubmoduleSystem.isometryCone _ _).dist_eq]
theorem distIdentity_24 (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (h : x.IsFiltrationOn I)
    (h' : x'.IsFiltrationOn I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.distIdentity_42 ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.dist_lift ϱ I x x' h h',
    b.distIdentity_42 ⟨I, h⟩ ⟨I, h'⟩]
theorem relIdentity_42 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → PartitionPath MixedAlphabetIndex}
    (h : ∀ i, (y i).IsFinitelySupportedFiltration) (a : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := b.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((b.F (y i)).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := W.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.comapBound ρ, b.comapBound.appIdentity_7]
  simp only [SubmoduleSystem.Hom.appIdentity_6, b.appEqStep (h _)]
theorem existsSubalgebraAlgebraicIndependent {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    FiniteMassSubmoduleSystem.rank (M := b.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := b.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((b.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))) :=
  (b.relIdentity_42 v (fun i => (c.ofFnInProof (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.relIdentity_42 v (fun i => (c.ofFnInProof (h i)).2) a).symm
def cardIdentity : GaussianGeometry K where
  M := b.M
  mass := b.eNNRealLeMetric
  F := b.F
  act := b.act.toAction
  rank_act := b.act.logLeNatAbs
  act_step_eq_step_move := b.actEqMove
  chain := b.differentialEqAevalAeval
  normal := b.subEqSubmoduleSystem
  scale := b.evalIff
  add := b.add
  lift := b.lift
  dist_lift := b.distIdentity_24
  power := b.existsSubalgebraAlgebraicIndependent
theorem algebraMapIdentity_43 (g : renamingGroup MixedAlphabetIndex) (y : b.cardIdentity.M.F) :
    FiniteMassSubmoduleSystem.mapFiltration b.φ (b.comapBound Unit) (g • y) = g • FiniteMassSubmoduleSystem.mapFiltration b.φ (b.comapBound Unit) y :=
  L2Filtration.ext (funext fun a => b.map_act g Unit (y.step a))
theorem cardIdentityEqU : ∀ U ∈ W.stepSubspaces, ∃ V ∈ b.cardIdentity.stepSubspaces, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.appEqStep hx a⟩
theorem cardIdentityEqUniv {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.genClosure W.stepSubspaces ι) :
    b.cardIdentity.M.genClosure b.cardIdentity.stepSubspaces ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := FiniteMassSubmoduleSystem.submoduleSystemEqB b.φ b.cardIdentityEqU hB
    ⟨A', hA', (FiniteMassSubmoduleSystem.appSub b.φ (b.comapBound ι) A A').symm.trans_lt (e ▸ hd)⟩
end BelowInProof
theorem asIdealIdentity (W : GaussianGeometry K) :
    ∃ b : BelowInProof W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.genClosure W.stepSubspaces ι := by
  classical
  have hF (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) :
      W.F x ∈ Set.range (FiniteMassSubmoduleSystem.mapFiltration (W.M.genInProof_3 W.stepSubspaces) (FiniteMassSubmoduleSystem.genInProof_4 Unit)) := by
    rw [FiniteMassSubmoduleSystem.rangeEqStep]; exact fun a => FiniteMassSubmoduleSystem.aMembership_7 (SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := FiniteMassSubmoduleSystem.ClosedAppSubAppData.appIdentity_2 (𝒰 := W.stepSubspaces) (⟨W.act, W.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData _ W.M)
    fun g U hU => FiniteMassSubmoduleSystem.aMembership_7 (GaussianGeometry.IsStepGenerated.arithmeticActionImpl (SubmoduleSystem.GeneratedBy.gen hU) g)
  exact ⟨⟨W.M.gen W.stepSubspaces, W.M.genInProof_3 W.stepSubspaces, FiniteMassSubmoduleSystem.genInProof_4,
    fun x => if h : x.IsFinitelySupportedFiltration then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => FiniteMassSubmoduleSystem.rangeIdentity_31⟩
end ArithmeticProofFramework.ResidueGeometry
