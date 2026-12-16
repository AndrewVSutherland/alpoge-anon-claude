module

public import P.PrimeDigitModels.StableGLModPrimePower.Both

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (Is evalEqFderiv move existsCharZeroIsAlgClosed subringTop top)
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (topEqSubmoduleSize moveEqTop existsArithmeticAbelianHeights)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (dependsOnSubmoduleSize dependsOnInProof_5)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
export _root_.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData (spanInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (CharZeroCondition_2 spanIdentity isClosedInProof coordInProof submoduleSize_5 setoidEqElimInr)
export _root_.ArithmeticProofFramework.ResidueGeometry (unionIdentity_2 sMulCommClassGe submoduleSizeIdentity_2 iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2
export _root_.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2 (box spanInProof subMembership smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition (mono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : stableGLModPow p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem logHeightLeLog (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev vEqZero (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := linearForm _ ι (column g l)

private theorem locIdentity_23 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) :
    vEqZero ι g l = moveVar (stableGLToRenaming _ ι g) (coordVar _ (ι l)) :=
  (matrixZModEqFinsupp (logHeightLeLog p j) ι g l).symm

private theorem coordIff (m : ℕ) (ω ω' : MixedSampleSpace) :
    coordVar (p ^ (j + 1)) m ω = coordVar _ m ω' ↔ ω (coordIndex (p ^ (j + 1)) m) = ω' (coordIndex _ m) := by
  have lt : ∀ ω : MixedSampleSpace, (ω (coordIndex (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (logHeightLeLog p j))
  rw [coordVar, coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem dependsOnGtCoord (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => coordVar q (ι l) ω) ↑(s.image fun l => coordIndex q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem coordGtLocGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => vEqZero ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := IsUniformLocal.locInProof (coordGt (logHeightLeLog p j) (i.trans ι)) (stableGLToRenaming _ ι g)
  convert h using 1; funext ω α; exact congrFun (locIdentity_23 ι g (i α)) ω

theorem embeddingSubtypeGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) : IsUniformLocal fun ω (l : s) => vEqZero ι g l ω :=
  coordGtLocGt ι g (Function.Embedding.subtype _)

theorem memSingletonSelfSubgroupZMod (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (vEqZero ι g l) :=
  (iffCardSubmoduleIndep.1 (coordGtLocGt ι g (Function.Embedding.punit l))).1 ()

theorem coordSubgroupZMod (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod ι g l).Is (vEqZero ι g l) := by
  have h := coordInProof (logHeightLeLog p j) (ι l)
  unfold FamElimInrDepNilData.Is at h ⊢; rw [locIdentity_23, setoidEqElimInr, h]; rfl

theorem locEqMul (g' : stableGLModPow p j) (l : ℕ) : moveVar (stableGLToRenaming _ ι g') (vEqZero ι g l) = vEqZero ι (g' * g) l :=
  matrixZModIdentity_2 ι (logHeightLeLog p j) g' _

theorem indepGt_10 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => vEqZero ι g l ω) fun ω (l : t) => vEqZero ι g l ω := by
  have key := Indep.locInProof (indepInProof (dependsOnGtCoord (p ^ (j + 1)) ι s)
    (dependsOnGtCoord (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (iffBoth.1 e)).2 h))
    (stableGLToRenaming _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (locIdentity_23 ι g l) ω

theorem matrixZModEqZ {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I z)
    (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I) (g : stableGLModPow p j) : stableGLToRenaming _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (stableGL.atTopSubgroup g).exists
  refine h _ _ (renamingMatrixZMod ι (logHeightLeLog p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem rangeImage_3 (hg : stableGL.ActsBelow g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (matrixZModSubgroupZMod ι g l).subringInProof_3 z) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d) z := by
  have h1 := RenamingDisjointCondition.mono (I := {coordIndex (p ^ (j + 1)) (ι l)}) (y := (stableGLToRenaming _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using RenamingDisjointCondition.renaming h1 (renamingMatrixZMod ι (logHeightLeLog p j) hg)

def finrankIdentityLowRange (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) : Set W.M.F :=
  {z | ∀ l, RadialMetricAction.IdealIndRenameBindData ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) z}

theorem evalIffSmul_3 : SmulBoxSpanDisjointUnionRightData (finrankIdentityLowRange W ι g) := by
  have o l := FamElimInrDepNilData.topInProof (W := W) (matrixZModSubgroupZMod ι g l)
  refine ⟨fun l => by simp [RadialMetricAction.IdealIndRenameBindData, RadialMetricAction.matrixEqZero_2], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).iffStepAddComm.1 ((o l).smulStep ((o l).iffStepAddComm.2 (hz l)) c)
  · exact (o l).iffStepAddComm.1
      ((o l).stepInProof ((o l).iffStepAddComm.2 (hx l)) ((o l).iffStepAddComm.2 (hy l)))

private theorem oneSmulEq_5 {a : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (h : Renaming a.1 I) :
    a • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (FamElimInrDepNilData.subIdentityBackEq (B := ⟨a, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) h.valuationBoundIdentity.2).trans (one_smul _ _)

theorem submoduleSizeIdentity_4 {a : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (h : Renaming a.1 I) :
    a • entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize I) ∧ a • negCoordinateFiltration W I = negCoordinateFiltration W I := by
  refine ⟨?_, oneSmulEq_5 h⟩
  rw [locIdentity a ⟨I, ExportDependsOnTheory.dependsOnSubmoduleSize I⟩]
  refine leAntisymmSetoidBoundEq (fun _ _ e => (ExportDependsOnTheory.dependsOnInProof_5 h (ExportDependsOnTheory.dependsOnSubmoduleSize I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm MixedSampleSpace).symm ω) ((↑a : Equiv.Perm MixedSampleSpace).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem subMembershipIdentity_17 (a : mixedRenamingGroup) (n n' : W.M.F) (b : ℝ) : a • subMembership n n' b = subMembership (a • n) (a • n') b := by
  unfold subMembership; rw [isometrySmulLipschitzWithEq, sMulCommClassGe, sMulCommClassGe]

theorem matrixZModEqMul (g' : stableGLModPow p j) : stableGLToRenaming _ ι g' • AddSubmonoidIsFormCondition W ι g β = AddSubmonoidIsFormCondition W ι (g' * g) β := by
  unfold AddSubmonoidIsFormCondition; rw [spanIdentity_2]; refine spanIdentity fun l _ => ?_
  have hB : matrixZModSubgroupZMod ι (g' * g) l = FamElimInrDepNilData.move (stableGLToRenaming (p ^ (j + 1)) ι g') (matrixZModSubgroupZMod ι g l) := by
    simp [matrixZModSubgroupZMod, FamElimInrDepNilData.move, map_mul]
  rw [hB, (FamElimInrDepNilData.moveEqTop _ _).1, (FamElimInrDepNilData.moveEqTop _ _).2, subMembershipIdentity_17]

theorem rangeImage_4 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d) (AddSubmonoidIsFormCondition W ι g β) := by
  have hc := (isClosedInProof (X := W.M.F) (coordIndices (p ^ (j + 1)) ι d)).1
  unfold AddSubmonoidIsFormCondition; refine SmulBoxSpanDisjointUnionRightData.spanInProof hc fun l hl => ?_
  have hLdNonneg : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := FamElimInrDepNilData.subringTop (W := W) (matrixZModSubgroupZMod ι g l)
  exact hc.box _ (hc.smul _ _ (rangeImage_3 hg hLdNonneg ht)) _ (hc.smul _ _ (rangeImage_3 hg hLdNonneg hn))

theorem existsSubgroupZModSubgroup (W : ResidueGaussianGeometry p) (j d : ℕ) : ∃ τ : mixedRenamingGroup, ∀ (g : stableGLModPow p j) (β : ℕ →₀ ℝ),
    stableGL.ActsBelow g d → β.support ⊆ Finset.range d → τ • AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β := by
  obtain ⟨τ, hc, hm⟩ := matrixZModIdentity_10 (logHeightLeLog p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold AddSubmonoidIsFormCondition; rw [spanIdentity_2]; refine spanIdentity fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : FamElimInrDepNilData.move τ (matrixZModSubgroupZMod evenEmbedding g l) = ⟨stableGLToRenaming _ submoduleSubfieldZMod_4 g * τ, {coordIndex (p ^ (j + 1)) (evenEmbedding l)}⟩ := by
    simp [matrixZModSubgroupZMod, FamElimInrDepNilData.move, hc g hg]
  have ht : (FamElimInrDepNilData.move τ (matrixZModSubgroupZMod evenEmbedding g l)).top W = (matrixZModSubgroupZMod submoduleSubfieldZMod_4 g l).top W := by
    rw [hB]; unfold FamElimInrDepNilData.top FamElimInrDepNilData.existsArithmeticAbelianHeights; simp [matrixZModSubgroupZMod, Subgroup.coe_mul, SamplePartition.move_mul, h1]
  have hn : (FamElimInrDepNilData.move τ (matrixZModSubgroupZMod evenEmbedding g l)).existsCharZeroIsAlgClosed W = (matrixZModSubgroupZMod submoduleSubfieldZMod_4 g l).existsCharZeroIsAlgClosed W := by
    refine FamElimInrDepNilData.subIdentityBackEq ?_
    rw [hB]; unfold FamElimInrDepNilData.evalEqFderiv; simp [matrixZModSubgroupZMod, Subgroup.coe_mul, SamplePartition.move_mul, h2]
  rw [subMembershipIdentity_17, ← (FamElimInrDepNilData.moveEqTop _ _).1, ← (FamElimInrDepNilData.moveEqTop _ _).2, ht, hn]

variable [W.IsDense]

private theorem submoduleSize_21 {I : Finset MixedAlphabetIndex} {x : W.M.F} (h : RenamingDisjointCondition I x) :
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x :=
  (submoduleSize_3 I).iffStepAddComm.1 h.comapBound

private theorem submoduleSize_19 {I J : Finset MixedAlphabetIndex} {x : W.M.F} (h : RenamingDisjointCondition J x) (hd : Disjoint I J) :
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x :=
  (submoduleSize_3 I).iffStepAddComm.1 fun t => submoduleSize_5 (h.existsMvPolynomialAeval hd t)

omit [W.IsDense] in
private theorem unfoldSmulInvSmul (r : mixedRenamingGroup) {a b z : W.M.F} (hp : RadialMetricAction.IdealIndRenameBindData a b (r⁻¹ • z)) :
    RadialMetricAction.IdealIndRenameBindData (r • a) (r • b) z := by
  unfold RadialMetricAction.IdealIndRenameBindData at hp ⊢; rw [← smul_inv_smul r z, matrixIdentity_11, matrixIdentity_11]; exact hp

theorem zMembership_11 {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I ((stableGLToRenaming _ ι g)⁻¹ • z))
    (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {coordIndex (p ^ (j + 1)) (ι l)}) : z ∈ finrankIdentityLowRange W ι g := by
  intro l; rw [FamElimInrDepNilData.topEqSubmoduleSize]; apply unfoldSmulInvSmul
  rcases hI l with hn | hsub
  · exact submoduleSize_19 h (Finset.disjoint_singleton_left.2 hn)
  · exact submoduleSize_21 (RenamingDisjointCondition.mono h hsub)

theorem zMembership_10 {m : ℕ} {z : W.M.F} (h : (matrixZModSubgroupZMod ι g m).subringInProof_3 z) : z ∈ finrankIdentityLowRange W ι g := by
  refine zMembership_11 (I := {coordIndex (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : coordIndex (p ^ (j + 1)) (ι l) = coordIndex (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem zMembership_6 {m : ℕ} {z : W.M.F} (h : IsFixedByStabilizer (vEqZero ι g m) z) : z ∈ finrankIdentityLowRange W ι g := by
  refine zMembership_10 (m := m) ?_
  have h' := IsFixedByStabilizer.smul h (stableGLToRenaming _ ι g)⁻¹
  rw [locIdentity_23, ← locIdentity_4, inv_mul_cancel] at h'
  exact h'.renamingZIdentity (dependsOnCoord_2 (Finset.mem_singleton_self _))

theorem zMembership_5 {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I z)
    (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I) (g : stableGLModPow p j) : z ∈ finrankIdentityLowRange W ι g :=
  zMembership_11 (I := I) (by rwa [inv_smul_eq_iff.2 (matrixZModEqZ h hI g).symm])
    fun l => Or.inl (hI l)

theorem subMembershipGtMatrix (l : ℕ) (b : ℝ) :
    CharZeroCondition_2 (finrankIdentityLowRange W ι g) (subMembership ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) b)
      fun z => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) := by
  obtain ⟨h1, h2⟩ := FamElimInrDepNilData.subringTop (W := W) (matrixZModSubgroupZMod ι g l)
  exact CharZeroCondition_2.subMembership evalIffSmul_3 (zMembership_10 h1) (zMembership_10 h2) (fun z hz => hz l) b

theorem sumGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (β : ℕ →₀ ℝ) : CharZeroCondition_2 (finrankIdentityLowRange W ι g) (AddSubmonoidIsFormCondition W ι g β)
    fun z => β.sum fun l b => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) :=
  (CharZeroCondition_2.spanInProof evalIffSmul_3 fun l _ => subMembershipGtMatrix l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem valueEqZero_109 : AddSubmonoidIsFormCondition W ι g 0 = 0 := by simp [AddSubmonoidIsFormCondition]

theorem addIdentity_125 : AddSubmonoidIsFormCondition W ι g (β + β') = AddSubmonoidIsFormCondition W ι g β ⊞₂ AddSubmonoidIsFormCondition W ι g β' :=
  (sumGt ι g _).isomorphicImpl (CharZeroCondition_2.box evalIffSmul_3 (sumGt ι g β) (sumGt ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem sumGtIsomorphicEq (c : ℝ≥0) : AddSubmonoidIsFormCondition W ι g ((c : ℝ) • β) = c • AddSubmonoidIsFormCondition W ι g β := by
  refine (sumGt ι g _).isomorphicImpl (CharZeroCondition_2.smul evalIffSmul_3 (sumGt ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem finsuppEqSubMembership (l : ℕ) (b : ℝ) :
    AddSubmonoidIsFormCondition W ι g (Finsupp.single l b) = subMembership ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) b :=
  (sumGt ι g _).isomorphicImpl (subMembershipGtMatrix l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem finsuppIdentity_15 (l : ℕ) (c : ℝ≥0) :
    AddSubmonoidIsFormCondition W ι g (Finsupp.single l c) = c • entropyFiltration W (vEqZero ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [finsuppEqSubMembership, (coordSubgroupZMod ι g l).top]; simp [subMembership, h0, RadialMetricAction.valueEqZero_3]

theorem finsuppEqMatrixZMod (s : Finset ℕ) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) =
        stableGLToRenaming _ ι g • entropyFiltration W (submoduleSize (s.image fun l => coordIndex (p ^ (j + 1)) (ι l))) ∧
      AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        stableGLToRenaming _ ι g • negCoordinateFiltration W (s.image fun l => coordIndex (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : entropyFiltration W (submoduleSize (∅ : Finset MixedAlphabetIndex)) = 0 := by
      rw [← valueEqZero_20 (W := W) ()]
      exact leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : negCoordinateFiltration W (∅ : Finset MixedAlphabetIndex) = 0 := by
      have := submoduleSize_3 (W := W) (∅ : Finset MixedAlphabetIndex)
      rwa [L2Filtration.IsOpposite, h0, xIdentity] at this
    simp [h0, h1, valueEqZero_4, valueEqZero_109]
  | insert a s ha ih =>
    have hd : Disjoint {coordIndex (p ^ (j + 1)) (ι a)} (s.image fun l => coordIndex (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (iffBoth.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_125, addIdentity_125, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, submoduleSizeIdentity_2 hd, unionIdentity_2 hd, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq,
      finsuppEqSubMembership, finsuppEqSubMembership]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [subMembership, FamElimInrDepNilData.topEqSubmoduleSize, FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod, hm, RadialMetricAction.valueEqZero_3]

theorem rangeEqSubmoduleSize (hg : stableGL.ActsBelow g d) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) ι d)) ∧
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = negCoordinateFiltration W (coordIndices (p ^ (j + 1)) ι d) := by
  have hr := submoduleSizeIdentity_4 (W := W) (renamingMatrixZMod ι (logHeightLeLog p j) hg)
  exact ⟨(finsuppEqMatrixZMod _).1.trans hr.1, (finsuppEqMatrixZMod _).2.trans hr.2⟩

theorem finsuppIdentity_22 (s : Finset ℕ) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) = entropyFiltration W fun ω (l : s) => vEqZero ι g l ω := by
  rw [(finsuppEqMatrixZMod s).1, locIdentity _ ⟨_, ExportDependsOnTheory.dependsOnSubmoduleSize _⟩]
  refine leAntisymmSetoidBoundEq (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [locIdentity_23, moveVar] at this ⊢
    exact (coordIff _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => coordIndex (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [locIdentity_23, moveVar] at this ⊢
    exact (coordIff _ _ _).2 this

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
