module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

private theorem iseqvLeSupLeft {r s : Setoid (SampleSpace MixedAlphabetIndex)} {ω μ ω' : SampleSpace MixedAlphabetIndex} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem valuationBoundIdentity_8 (A I : Finset MixedAlphabetIndex) : coordinatePartition (A \ I) = coordinatePartition A ⊔ outsidePartition I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (ElimCondition.valuationBoundBound Finset.sdiff_subset) ElimCondition.memSdiffLe)
  simp only [ElimCondition.valuationBoundIff, Finset.mem_sdiff] at h
  exact iseqvLeSupLeft (μ := fun n => if n ∈ I then ω n else ω' n)
    (ElimCondition.valuationBoundIff.2 fun _ _ => by grind) (ElimCondition.iffElimCondition.2 fun _ _ => by grind)

theorem valuationBoundIdentity_20 (A I : Finset MixedAlphabetIndex) : outsidePartition (A \ I) = coordinatePartition I ⊓ outsidePartition A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, ElimCondition.valuationBoundIff, ElimCondition.iffElimCondition, Finset.mem_sdiff]; grind

theorem valuationBoundIdentity_3 (I J : Finset MixedAlphabetIndex) : coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J :=
  ExportDependsOnTheory.valuationBoundIdentity_3 I J

theorem unionIdentity_7 (I J : Finset MixedAlphabetIndex) : outsidePartition (I ∪ J) = outsidePartition I ⊔ outsidePartition J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (ElimCondition.hnLeInProof Finset.subset_union_left) (ElimCondition.hnLeInProof Finset.subset_union_right))
  simp only [ElimCondition.iffElimCondition, Finset.mem_union, not_or] at h
  exact iseqvLeSupLeft (μ := fun n => if n ∈ I then ω' n else ω n)
    (ElimCondition.iffElimCondition.2 fun _ _ => by grind) (ElimCondition.iffElimCondition.2 fun _ _ => by grind)

theorem moveIdentity_14 {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (outsidePartition I).move g.1 = outsidePartition I := by
  rw [ExportDependsOnTheory.valuationBoundIdentity_29 hd, SamplePartition.moveIdentity_7, hg.valuationBoundIdentity.1,
    (hg.mono Finset.subset_union_right).valuationBoundIdentity.2]

theorem stepEqAct_2 (g : mixedRenamingGroup) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem actMembership {g : mixedRenamingGroup} {J J' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition J).move g.1 = coordinatePartition J')
    (h₂ : (outsidePartition J).move g.1 = outsidePartition J') {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J) :
    (W.act.hom g).app Unit U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.act_step_eq_step_move g x a ⟨_, hx⟩⟩

theorem moveSubset {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) :
    stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I ⊆ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, ElimCondition.monoFinite hx h, e⟩

theorem actEqU {g : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.act_step_eq_step_move g x a hx, hxJ.moveEqX hg hd]

theorem StepIntegrableCondition_2.move {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition I').move g.1 = coordinatePartition I)
    (h₂ : (outsidePartition I').move g.1 = outsidePartition I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : StepIntegrableCondition_2 W I' S) :
    StepIntegrableCondition_2 W I ((W.act.hom g).app ι S) := by
  refine FiniteMassSubmoduleSystem.appMembership_2 (W.rank_act g ι) (fun U hU => ?_) h
  obtain ⟨J, hJImpl, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, hPrimrecSuccEqZero_14⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).valuationBoundIdentity
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, hJImpl.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, actMembership ?_ ?_ (moveSubset hJ' hU)⟩
  · rw [valuationBoundIdentity_8, SamplePartition.moveIdentity_12, hfB, h₂, ← valuationBoundIdentity_8]
  · rw [valuationBoundIdentity_20, SamplePartition.moveIdentity_7, h₁, hPrimrecSuccEqZero_14, ← valuationBoundIdentity_20]

theorem StepIntegrableCondition.move {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition I').move g.1 = coordinatePartition I)
    (h₂ : (outsidePartition I').move g.1 = outsidePartition I) {y : W.M.F} (h : StepIntegrableCondition W I' y) :
    StepIntegrableCondition W I (g • y) := fun t => StepIntegrableCondition_2.move h₁ h₂ (h t)

theorem topBot_7 (𝒰 : Set (W.M.Sub Unit)) : TopBotSupIInfSubtypeData (W.M.genClosure 𝒰 Unit) where
  top := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleEqTop (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact FiniteMassSubmoduleSystem.aMembership_7 (SubmoduleSystem.GeneratedBy.comap 0 (SubmoduleSystem.GeneratedBy.bot Unit))
  bot := FiniteMassSubmoduleSystem.aMembership_7 (SubmoduleSystem.GeneratedBy.bot Unit)
  sup := (FiniteMassSubmoduleSystem.submoduleSystemGt_4 𝒰).sup
  inf := (FiniteMassSubmoduleSystem.submoduleSystemGt_4 𝒰).inf
  lim := fun _ => FiniteMassSubmoduleSystem.sMembership_9

theorem isClosedInProof_5 (I : Finset MixedAlphabetIndex) :
    SmulBoxSpanDisjointUnionRightData {y | StepIntegrableCondition W I y} ∧ IsClosed {y | StepIntegrableCondition W I y} :=
  have h := topBot_7 (W := W) (subInProof_66 W I)
  ⟨⟨h.stepEqBot, fun c _ => h.stepBoundInProof c, fun _ hx _ => h.stepEqIcc hx⟩, h.isClosedImpl⟩

theorem StepIntegrableCondition.mono {I J : Finset MixedAlphabetIndex} {y : W.M.F} (h : StepIntegrableCondition W I y)
    (hJImpl : J ⊆ I) : StepIntegrableCondition W J y :=
  fun t => FiniteMassSubmoduleSystem.impMonoSubset (𝒰 := subInProof_66 W I) (𝒰' := subInProof_66 W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left hJImpl, hU⟩) (h t)

theorem StepIntegrableCondition.g {I I' : Finset MixedAlphabetIndex} {y : W.M.F} (h : StepIntegrableCondition W I y) {g : mixedRenamingGroup}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : StepIntegrableCondition W I (g • y) := by
  refine h.move ?_ (moveIdentity_14 hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, valuationBoundIdentity_8, SamplePartition.moveIdentity_12,
    (hg.mono Finset.subset_union_right).valuationBoundIdentity.1, hg.valuationBoundIdentity.2]

theorem moveIdentity_3 {I : Finset MixedAlphabetIndex} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) : RenamingDisjointCondition I y :=
  fun g _ hg hd => L2Filtration.ext (funext fun t => by
    rw [stepEqAct_2]
    exact FiniteMassSubmoduleSystem.appEqS_3 (W.rank_act g Unit)
        (fun _ => actEqU hg hd.symm) (h t))

theorem moveIdentity_4 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) : RenamingDisjointCondition I (W.F x) :=
  moveIdentity_3 fun t => FiniteMassSubmoduleSystem.aMembership_7 (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem existsSubmoduleSystem {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubmoduleSystem.GeneratedBy W.stepSubspaces ι S) :
    ∃ I, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, hJImpl⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (moveSubset Finset.subset_union_left hU);
        exact hJImpl.mono fun _ hU => .gen (moveSubset Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem submoduleSystemStrictBound {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, SubmoduleSystem.GeneratedBy W.stepSubspaces ι T ∧ RealValuedLattice.rankDistance S T < ε :=
  (show S ∈ W.M.genClosure W.stepSubspaces ι by rw [GaussianGeometry.IsDense.dense]; trivial) ε hε

theorem distLeRange_2 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset MixedAlphabetIndex) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, uniformMordellCountSharpEqRoot⟩ := Metric.dense_iff.1
    (L2Filtration.denseMembership (𝒟 := {S | SubmoduleSystem.GeneratedBy W.stepSubspaces Unit S}) (.gen W.subMembership_2) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => submoduleSystemStrictBound a) y ε hε
  have := fin.fintype
  choose names hCardEqStep using fun S : Set.range z.step => existsSubmoduleSystem (S.2.choose_spec ▸ uniformMordellCountSharpEqRoot _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (hCardEqStep ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (moveSubset (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem elimInrEqValuationBound {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (equivPerm_4 τ))
    (A : Finset MixedAlphabetIndex) : SamplePartition.move (equivPerm_7 τ) (coordinatePartition (A.image (equivPerm_4 τ))) = coordinatePartition A ∧
      SamplePartition.move (equivPerm_7 τ) (outsidePartition (A.image (equivPerm_4 τ))) = outsidePartition A := by
  have point (ω : MixedSampleSpace) (m : MixedAlphabetIndex) : equivPerm_7 τ ω (equivPerm_4 τ m) = ω m := by
    simp only [equivPerm_7, equivPerm_4, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [SamplePartition.move, ExportDependsOnTheory.symmApplyEqEquivEq inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, ElimCondition.valuationBoundIff, ElimCondition.iffElimCondition]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem RenamingDisjointCondition.existsMvPolynomialAeval {I I' : Finset MixedAlphabetIndex} {y : W.M.F} (h : RenamingDisjointCondition I y) (hd : Disjoint I' I) :
    StepIntegrableCondition W I' y := by
  refine (isClosedInProof_5 I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, uniformMordellCountSharpEqRoot⟩ := distLeRange_2 y (half_pos hε)
  obtain ⟨g, I'', indepFunGt, ex⟩ := existsDisjoint I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at indepFunGt
  have fix : g • y = y := h g _ (EquivPermCondition.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, indepFunGt.2.1.symm⟩)
  obtain ⟨τ, hg, inv, evalDistinct, -⟩ := ex
  obtain ⟨hMove_3, hMove_2⟩ := elimInrEqValuationBound inv I'
  rw [← hg, evalDistinct] at hMove_3 hMove_2
  refine ⟨g • z, StepIntegrableCondition.move hMove_3 hMove_2 fun t => FiniteMassSubmoduleSystem.aMembership_7
    (SubmoduleSystem.GeneratedBy.mono (𝒱 := subInProof_66 W I'') (fun _ hU => .gen ⟨J, indepFunGt.2.2, hU⟩) (uniformMordellCountSharpEqRoot t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end ArithmeticProofFramework.ResidueGeometry
