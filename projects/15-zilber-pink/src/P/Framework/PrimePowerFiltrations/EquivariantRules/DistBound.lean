module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.UnionSdiffOfSubsetDisjointSdiffTheory

open RadialMetricAction IsCompleteCAT0

section Cone

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' u x y : X}

theorem matrixIdentity_304 (h : n ⊞₂ n' = 0) (hu : IdealIndRenameBindData n n' u) (hx : IdealIndRenameBindData n n' x) (θ : ℝ≥0) :
    conePairing (u ⊞₂ θ • n') x = conePairing u x - θ * conePairing n x := by
  have hx' : conePairing x n + conePairing x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [boxMidIdentityEq]; exact valueEqZero_12 h θ
  rw [matrixIdentity, IdealIndRenameBindData.matrixBound h2 (hu.symm.stepCondition θ) (hx.symm.stepCondition θ), matrixIdentity_2,
    matrixIdentity x u, matrixIdentity n x]
  linear_combination (θ : ℝ) * hx'

theorem elimHxEq (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y)
    (hx' : IdealIndRenameBindData m m' x) (hy' : IdealIndRenameBindData m m' y) (hn : IdealIndRenameBindData m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [boxMidIdentityEq x y, IdealIndRenameBindData.elimInProof h hy hx, boxMidIdentityEq]
  rw [← IdealIndRenameBindData.elimInProof h' (IdealIndRenameBindData.box h' hx' hy') hn, e, IdealIndRenameBindData.elimInProof h' (IdealIndRenameBindData.box h' hx' hn) hy']

end Cone

variable {I J : Finset MixedAlphabetIndex}

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  ExportDependsOnTheory.dependsOnSubmoduleSize I

theorem submoduleSize_2 (h : I ⊆ J) : IsDeterminedBy (submoduleSize I) (submoduleSize J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem submoduleSize_15 (I J : Finset MixedAlphabetIndex) : IsDeterminedBy (submoduleSize (I ∪ J)) (pairVariables (submoduleSize I) (submoduleSize J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem zInProof (I J : Finset MixedAlphabetIndex) : IsDeterminedBy (pairVariables (submoduleSize I) (submoduleSize J)) (submoduleSize (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem submoduleSize_7 {Γ : Type} {Z : MixedSampleSpace → Γ} (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    IsDeterminedBy Z (submoduleSize I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : GaussianGeometry K}

private theorem submoduleConditionElimInr (I : Finset MixedAlphabetIndex) : (PartitionPath.negativeStep (⊤ : SamplePartition MixedAlphabetIndex) I).IsFiltrationOn I := by
  classical exact PartitionPath.submoduleCondition_2 le_top

theorem leTopMatrixCondition (I : Finset MixedAlphabetIndex) : RenamingDisjointCondition I (negCoordinateFiltration W I) := moveIdentity_4 (submoduleConditionElimInr I)

theorem matrixCondition_11 (I : Finset MixedAlphabetIndex) : IsPolarToInvariants (negCoordinateFiltration W I) := matrixCondition_6 ⟨I, submoduleConditionElimInr I⟩

theorem oneSmulEq_3 {g : mixedRenamingGroup} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I := by
  classical
  rw [negCoordinateFiltration, moveIdentity_2 g ⟨I, submoduleConditionElimInr I⟩]
  congr 1; funext t; simp only [PartitionPath.move, PartitionPath.negativeStep]; split_ifs
  exacts [by ext a b; unfold SamplePartition.move; simp, by rw [top_inf_eq]; exact hg.valuationBoundIdentity.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem topInProof_9 (h : RenamingDisjointCondition I x) : IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x :=
  (L2Filtration.IsOpposite.iffStepAddComm (submoduleSize_3 I)).mp (RenamingDisjointCondition.comapBound h)

theorem submoduleSize_18 (h : RenamingDisjointCondition J x) (hd : Disjoint I J) : IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x :=
  (L2Filtration.IsOpposite.iffStepAddComm (submoduleSize_3 I)).mp fun a => submoduleSize_5 (RenamingDisjointCondition.existsMvPolynomialAeval h hd a)

omit [W.IsDense] in
private theorem renamingZIdentity_2 {x : W.M.F} (hx : IsFixedByStabilizer (submoduleSize I) x) : RenamingDisjointCondition I x :=
  fun g _ hg hd' => hx g (Renaming.zIdentity_2 hg hd'.symm (dependsOnSubmoduleSize _))

private theorem matrixBound_277 (hd : Disjoint I J) {u x : W.M.F} (hu : RenamingDisjointCondition I u)
    (hx : RenamingDisjointCondition I x) (θ : ℝ≥0) :
    conePairing (box u (θ • negCoordinateFiltration W I)) x ≤ conePairing (box u (θ • negCoordinateFiltration W (I ∪ J))) x := by
  have e := matrixIdentity_304 (submoduleSize_3 I) (topInProof_9 hu) (topInProof_9 hx) θ
  have hJImpl : conePairing x (negCoordinateFiltration W J) = 0 := by
    rw [matrixIdentity]; exact matrixEqZero_6 hd.symm (matrixCondition_11 J) (leTopMatrixCondition J) hx
  have hparImpl : conePairing x (entropyFiltration W (submoduleSize I)) + conePairing x (negCoordinateFiltration W I) = 0 := topInProof_9 hx
  have b1Impl := matrixBound x u (θ • negCoordinateFiltration W (I ∪ J))
  have b2Impl := mul_le_mul_of_nonneg_left (matrixBound x (negCoordinateFiltration W I) (negCoordinateFiltration W J)) θ.coe_nonneg
  rw [unionIdentity_2 hd, matrixIdentity_2] at b1Impl
  rw [unionIdentity_2 hd, e, matrixIdentity (box _ _), matrixIdentity u, matrixIdentity (entropyFiltration W (submoduleSize I))]
  nlinarith

private theorem matrixBound_268 (hd : Disjoint I J) {u x : W.M.F} (hu : RenamingDisjointCondition I u)
    (hx : IsFixedByStabilizer (submoduleSize (I ∪ J)) x) (θ : ℝ≥0) :
    conePairing (box u (θ • negCoordinateFiltration W (I ∪ J))) x ≤ conePairing (box u (θ • negCoordinateFiltration W I)) x := by
  have hxo : RenamingDisjointCondition (I ∪ J) x := renamingZIdentity_2 hx
  have e := matrixIdentity_304 (submoduleSize_3 (I ∪ J))
    (topInProof_9 fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (topInProof_9 hxo) θ
  have hparImpl : conePairing x (entropyFiltration W (submoduleSize (I ∪ J))) + conePairing x (negCoordinateFiltration W (I ∪ J)) = 0 := topInProof_9 hxo
  have hpos : 0 ≤ conePairing (entropyFiltration W (submoduleSize J)) x :=
    matrixNonneg submoduleInProof_64 submoduleInProof_68 (submoduleSize_4 J) (IsFixedByStabilizer.impMono hx (ExportDependsOnTheory.locSubmoduleSize _))
  have b1Impl := matrixBound x u (θ • negCoordinateFiltration W I)
  have b2Impl := matrixBound x (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W (I ∪ J))
  rw [← unionIdentity hd] at b2Impl
  rw [matrixIdentity_2] at b1Impl
  have b3Impl := mul_le_mul_of_nonneg_left b2Impl θ.coe_nonneg
  have b4Impl : 0 ≤ (θ : ℝ) * conePairing x (entropyFiltration W (submoduleSize J)) := mul_nonneg θ.coe_nonneg (by rwa [matrixIdentity])
  rw [e, matrixIdentity (box _ _), matrixIdentity u, matrixIdentity (entropyFiltration W (submoduleSize (I ∪ J)))]
  nlinarith

theorem univMembership_6 (hd : Disjoint I J) (hu : RenamingDisjointCondition I u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize (I ∪ J)) (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  obtain ⟨c₁, k₁⟩ : SmulBoxSpanDisjointUnionRightData {y : W.M.F | IsFixedByStabilizer (submoduleSize I) y} ∧ IsClosed _ := isClosedIdentity_2 _
  obtain ⟨c₂, k₂⟩ : SmulBoxSpanDisjointUnionRightData {y : W.M.F | IsFixedByStabilizer (submoduleSize (I ∪ J)) y} ∧ IsClosed _ := isClosedIdentity_2 _
  obtain ⟨algebraMapInProof, realInProof_67⟩ := isClosedInProof (X := W.M.F) I
  set zeroMembership_2 := box u (θ • negCoordinateFiltration W I)
  have pc := projIdentity c₂ k₂ (box u (θ • negCoordinateFiltration W (I ∪ J)))
  have pc₁ := projIdentity c₁ k₁ zeroMembership_2
  change proj {y : W.M.F | IsFixedByStabilizer (submoduleSize (I ∪ J)) y} _ = proj {y | IsFixedByStabilizer (submoduleSize I) y} zeroMembership_2
  set p := proj {y : W.M.F | IsFixedByStabilizer (submoduleSize (I ∪ J)) y} _
  set p₁ := proj {y | IsFixedByStabilizer (submoduleSize I) y} zeroMembership_2
  have hp₁ : IsFixedByStabilizer (submoduleSize (I ∪ J)) p₁ := IsFixedByStabilizer.mono pc₁.1 (submoduleSize_2 Finset.subset_union_left)
  have hq : proj {y | RenamingDisjointCondition I y} p = proj {y | IsFixedByStabilizer (submoduleSize I) y} p :=
    projMatrixIdentity hd (dependsOnSubmoduleSize I) (dependsOnSubmoduleSize J) (IsFixedByStabilizer.mono pc.1 (submoduleSize_15 I J))
  have lieInProof_7 := projIdentity algebraMapInProof realInProof_67 p
  have hsq := DependsOnIndATheory.powEqProj algebraMapInProof realInProof_67 p
  rw [hq] at lieInProof_7 hsq
  set q := proj {y | IsFixedByStabilizer (submoduleSize I) y} p
  have s1 := matrixBound_268 hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := lieInProof_7.2.2.1 zeroMembership_2 (algebraMapInProof.box _ hu _ (algebraMapInProof.smul θ _ (leTopMatrixCondition I)))
  have s3Impl := pc₁.2.2.1 q (projIdentity c₁ k₁ p).1
  have s4Impl := matrixLeDist_3 p₁ 0 q 0
  simp only [matrixEqZero_2, matrixEqZero, sub_zero, add_zero] at s4Impl
  change conePairing p₁ q ≤ radius p₁ * radius q at s4Impl
  have hZeroMembershipIdentity : RenamingDisjointCondition I p₁ := projIdentityRenamingZIdentity (dependsOnSubmoduleSize I) zeroMembership_2
  have t1 := matrixBound_277 hd hu hZeroMembershipIdentity θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [matrixIdentity p zeroMembership_2, matrixIdentity q zeroMembership_2] at s2
  have hqp : radius q ≤ radius p := by nlinarith [sq_nonneg (dist p q), valueNonneg q, valueNonneg p]
  have hpp : radius p ≤ radius p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (valueNonneg p₁), valueNonneg p, valueNonneg p₁]
  have hd2Impl : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [integrableOnEqIoi p p₁, mul_le_mul hpp hpp (valueNonneg p) (valueNonneg p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hd2Impl (sq_nonneg _)))

theorem submoduleSizeIdentity_14 (h : I ⊆ J) (hu : RenamingDisjointCondition I u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize J) (u ⊞₂ θ • negCoordinateFiltration W J) = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  have e := univMembership_6 (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem submoduleSizeIdentity_8 (hI : RenamingDisjointCondition I u) (hJImpl : RenamingDisjointCondition J u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) = projFixedByStabilizer (submoduleSize J) (u ⊞₂ θ • negCoordinateFiltration W J) :=
  (submoduleSizeIdentity_14 Finset.subset_union_left hI θ).symm.trans (submoduleSizeIdentity_14 Finset.subset_union_right hJImpl θ)

theorem lamSubmoduleIdentity_2 (hd : Disjoint I J) {u₁ lamSubmodule : W.M.F} (h₁ : RenamingDisjointCondition I u₁) (h₂ : RenamingDisjointCondition J lamSubmodule)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ lamSubmodule) ⊞₂ θ • negCoordinateFiltration W (I ∪ J) = (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J) := by
  have o (I : Finset MixedAlphabetIndex) : box (θ • negCoordinateFiltration W I) (θ • entropyFiltration W (submoduleSize I)) = 0 := by
    rw [boxMidIdentityEq]; exact valueEqZero_12 (submoduleSize_3 I) θ
  have hn := (submoduleSize_18 (leTopMatrixCondition (W := W) I) hd.symm).smul θ
  rw [unionIdentity_2 hd, boxIdentity]
  exact elimHxEq (o I) (o J) ((topInProof_9 h₁).symm.stepCondition θ) ((submoduleSize_18 h₂ hd).symm.stepCondition θ)
    ((submoduleSize_18 h₁ hd.symm).symm.stepCondition θ) ((topInProof_9 h₂).symm.stepCondition θ) (hn.symm.stepCondition θ)

theorem distBound_130 (hd : Disjoint I J) {u₁ lamSubmodule : W.M.F} (h₁ : RenamingDisjointCondition I u₁) (h₂ : RenamingDisjointCondition J lamSubmodule)
    (θ : ℝ≥0) (n₁ : IsPolarToInvariants u₁) (n₁' : IsPolarToInvariants (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I))) :
    dist (projFixedByStabilizer (submoduleSize (I ∪ J)) ((u₁ ⊞₂ lamSubmodule) ⊞₂ θ • negCoordinateFiltration W (I ∪ J)))
        (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ projFixedByStabilizer (submoduleSize J) (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • negCoordinateFiltration W I) (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I)) *
        radius (polynomialIff (projFixedByStabilizer (submoduleSize J) (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J))) := by
  have hloc := ExportDependsOnTheory.locSubmoduleSize I
  rw [lamSubmoduleIdentity_2 hd h₁ h₂ θ, projMonoEq (submoduleSize_15 I J) (zInProof I J)]
  exact distBound_140 hd (dependsOnSubmoduleSize I) (dependsOnSubmoduleSize J)
    ((isClosedInProof I).1.box _ h₁ _ ((isClosedInProof I).1.smul θ _ (leTopMatrixCondition I)))
    ((isClosedInProof J).1.box _ h₂ _ ((isClosedInProof J).1.smul θ _ (leTopMatrixCondition J)))
    (matrixCondition_5 (submoduleSize_3 I) ⟨matrixCondition hloc, I, renamingZIdentity_2 (submoduleMatrix_3 hloc)⟩
      ⟨matrixCondition_11 I, I, leTopMatrixCondition I⟩ n₁ (RenamingDisjointCondition.comapBound h₁) θ).2 n₁'

end ArithmeticProofFramework.ResidueGeometry.UnionSdiffOfSubsetDisjointSdiffTheory
