module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

section NameSpanChartKindData

variable {I J : Finset MixedAlphabetIndex}

private theorem submoduleSizeEqValuationBound (I : Finset MixedAlphabetIndex) : entropyFiltration W (submoduleSize I) = W.F (PartitionPath.F (coordinatePartition I)) := by
  rw [entropyFiltration, setoidIdentity]

private theorem submoduleSize_24 {I D : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I)
    (h : Disjoint I D) : IdealIndRenameBindData (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D) (W.F x) := by
  rw [submoduleSizeEqValuationBound]
  show conePairing (W.F x) (W.F (PartitionPath.F (coordinatePartition D))) + conePairing (W.F x) (W.F (PartitionPath.negativeStep ⊤ D)) = 0
  rw [W.matrixEqZero_14 hx (PartitionPath.zeroLeOneMove le_rfl) h, W.matrixEqZero_14 hx (PartitionPath.submoduleCondition_2 le_top) h, add_zero]

private theorem topInProof_4 {I D : Finset MixedAlphabetIndex} (h : Disjoint I D) :
    IdealIndRenameBindData (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D) (entropyFiltration W (submoduleSize I)) :=
  submoduleSizeEqValuationBound (W := W) I ▸ submoduleSize_24 (PartitionPath.zeroLeOneMove le_rfl) h

theorem submoduleSizeIdentity_2 (hd : Disjoint I J) : entropyFiltration W (submoduleSize (I ∪ J)) = entropyFiltration W (submoduleSize I) ⊞₂ entropyFiltration W (submoduleSize J) := by
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof (ExportDependsOnTheory.dependsOnSubmoduleSize I)
    (ExportDependsOnTheory.dependsOnSubmoduleSize J) hd)).1, entropyFiltration, entropyFiltration, setoidIdentity_9, setoidIdentity, setoidIdentity, setoidIdentity, valuationBoundIdentity_3]

theorem unionIdentity_2 (hd : Disjoint I J) : negCoordinateFiltration W (I ∪ J) = negCoordinateFiltration W I ⊞₂ negCoordinateFiltration W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (PartitionPath.submoduleCondition_2 le_top) (PartitionPath.submoduleCondition_2 le_top) hd
  simp only [PartitionPath.negativeStep, PartitionPath.add, unionIdentity_7]; split_ifs <;> first | rfl | simp

theorem submoduleSize_3 (I : Finset MixedAlphabetIndex) : L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) :=
  submoduleSizeEqValuationBound (W := W) I ▸ W.valuationBound_30 I

theorem unionIdentity (hd : Disjoint I J) : negCoordinateFiltration W I = entropyFiltration W (submoduleSize J) ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [unionIdentity_2 hd, boxMidIdentityEq]
  exact (IdealIndRenameBindData.equivEqZero ((boxMidIdentityEq _ _).trans (submoduleSize_3 J))
    (submoduleSize_24 (PartitionPath.submoduleCondition_2 le_top) hd).symm).symm

theorem topEqSubmoduleSize (hd : Disjoint I J) : entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize (I ∪ J)) ⊞₂ negCoordinateFiltration W J := by
  rw [submoduleSizeIdentity_2 hd]; exact (IdealIndRenameBindData.equivEqZero (submoduleSize_3 J) (topInProof_4 hd)).symm

theorem submoduleSize_10 {S : W.M.Sub Unit} (h : S ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  rw [submoduleSizeEqValuationBound]
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (W.valuationBound_30 I) (W.normIdentity ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [PartitionPath.aevalIffEqX] using
    W.valuationBound_40 hx (PartitionPath.aevalIff_6 (I := ∅)) (Finset.disjoint_empty_right I) a

theorem submoduleSize_5 {S : W.M.Sub Unit} (h : StepIntegrableCondition_2 W I S) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  rw [submoduleSizeEqValuationBound]
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (W.valuationBound_30 I) (W.normIdentity ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [PartitionPath.add_comm', PartitionPath.aevalIffEqX] using W.valuationBound_40 (PartitionPath.aevalIff_6 (I := I)) hx hd a

theorem RenamingDisjointCondition.comapBound [W.IsDense] {y : W.M.F} (h : RenamingDisjointCondition I y) :
    L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y := by
  obtain ⟨α, α₀, α₁⟩ := GaussianGeometry.IsDense.exists_ne_zero_ne_one W
  rw [(submoduleSize_3 I).iffStepAddComm]
  refine (isClosedInProof_6 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, uniformMordellCountSharpEqRoot⟩ := distLeRange_2 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have isOpenInProof_36 := submoduleSize_3 (W := W) (J \ I)
  have hStarIdentity_3 : L2Filtration.IsOpposite (negCoordinateFiltration W (J \ I)) (entropyFiltration W (submoduleSize (J \ I))) := (boxMidIdentityEq _ _).trans isOpenInProof_36
  have hSubmoduleSizeIdentity_8 := submoduleSize_3 (W := W) (I ∪ J \ I)
  have pm := submoduleSizeIdentity_2 (W := W) hID ▸ IdealIndRenameBindData.box isOpenInProof_36 (topInProof_4 hID) (matrixIdentitySmul isOpenInProof_36)
  have pm' := unionIdentity_2 (W := W) hID ▸
    IdealIndRenameBindData.box isOpenInProof_36 (submoduleSize_24 (PartitionPath.submoduleCondition_2 le_top) hID) (matrixIdentitySmul hStarIdentity_3).symm
  have hProjIdentity_3 := FiniteMassSubmoduleSystem.projInProof_3 α₀ α₁ isOpenInProof_36
    (submoduleSizeEqValuationBound (W := W) _ ▸ (W.normIdentity ⟨_, PartitionPath.zeroLeOneMove le_rfl⟩).1) hSubmoduleSizeIdentity_8
    (isOpenInProof_36.iffStepAddComm.2 pm) (isOpenInProof_36.iffStepAddComm.2 pm') (submoduleSize_5 <| RenamingDisjointCondition.existsMvPolynomialAeval h hID.symm ·)
  have rangeLeStar := RadialMetricAction.matrixIdentityHnEq hStarIdentity_3 hSubmoduleSizeIdentity_8 pm.symm pm'.symm
  have comapBound := (show L2Filtration.IsOpposite _ _ from rangeLeStar.1).iffStepAddComm.2
    (rangeLeStar.2 _ (isOpenInProof_36.iffStepAddComm.1 hProjIdentity_3).symm (IsCompleteCAT0.projMembership (isClosedProjIdentity hSubmoduleSizeIdentity_8) y))
  rw [← topEqSubmoduleSize hID, boxMidIdentityEq, ← unionIdentity hID] at comapBound
  refine ⟨_, (submoduleSize_3 I).iffStepAddComm.1 comapBound, (IsCompleteCAT0.distBound_14 (isClosedProjIdentity hSubmoduleSizeIdentity_8) y
    (hSubmoduleSizeIdentity_8.iffStepAddComm.1 fun t => submoduleSize_10 (FiniteMassSubmoduleSystem.impMonoSubset (moveSubset ?_)
      (FiniteMassSubmoduleSystem.sMembership_3 (uniformMordellCountSharpEqRoot t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end NameSpanChartKindData

namespace FamElimInrDepNilData

private theorem moveEqBot (g : mixedRenamingGroup) : (⊥ : SamplePartition MixedAlphabetIndex).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [SamplePartition.move]; simp

private theorem elimInrEqTop_2 (g : mixedRenamingGroup) : (⊤ : SamplePartition MixedAlphabetIndex).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [SamplePartition.move]

theorem Is.top {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) : B.top W = entropyFiltration W Z := by
  simp only [FamElimInrDepNilData.top, entropyFiltration, show Setoid.ker Z = B.existsArithmeticAbelianHeights from h]

theorem topEqSubmoduleSize (B : FamElimInrDepNilData) : B.top W = B.g • entropyFiltration W (submoduleSize B.I) := by
  rw [locIdentity B.g (ExportDependsOnTheory.locSubmoduleSize B.I)]
  simp only [FamElimInrDepNilData.top, entropyFiltration, setoidEqElimInr, setoidIdentity, FamElimInrDepNilData.existsArithmeticAbelianHeights]

theorem topInProof (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) :=
  (FamElimInrDepNilData.topEqSubmoduleSize (W := W) B) ▸ setoidInProof_13 B.g (submoduleSize_3 B.I)

theorem moveEqTop (g : mixedRenamingGroup) (B : FamElimInrDepNilData) :
    (B.move g).top W = g • B.top W ∧ (B.move g).existsCharZeroIsAlgClosed W = g • B.existsCharZeroIsAlgClosed W := by
  simp [FamElimInrDepNilData.topEqSubmoduleSize, FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.move, mul_smul]

theorem subIdentityBackEq {B B' : FamElimInrDepNilData} (h : B.evalEqFderiv = B'.evalEqFderiv) : B.existsCharZeroIsAlgClosed W = B'.existsCharZeroIsAlgClosed W := by
  simp only [FamElimInrDepNilData.existsCharZeroIsAlgClosed, negCoordinateFiltration]; repeat rw [moveIdentity_2 _ ⟨_, PartitionPath.submoduleCondition_2 le_top⟩]
  congr 1; funext t; simp only [PartitionPath.move, PartitionPath.negativeStep, top_inf_eq]
  split_ifs <;> first | exact h | rw [moveEqBot, moveEqBot] | rw [elimInrEqTop_2, elimInrEqTop_2]

theorem iffSubringTopSubring {B B' : FamElimInrDepNilData} (h : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (h' : B.evalEqFderiv = B'.evalEqFderiv) (y : W.M.F) :
    B.subalgebraMvPolynomial W y ↔ B'.subalgebraMvPolynomial W y := by
  suffices ∀ {B B' : FamElimInrDepNilData}, B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights → B.evalEqFderiv = B'.evalEqFderiv → FamElimInrDepNilData.subalgebraMvPolynomial W B y → FamElimInrDepNilData.subalgebraMvPolynomial W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' hvImpl hc hy
  have back {V U} (e : SamplePartition.move B.g.1 V = SamplePartition.move B'.g.1 U) : SamplePartition.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (SamplePartition.move (B'.g⁻¹).1) e).trans (congrArg (SamplePartition.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [FamElimInrDepNilData.subalgebraMvPolynomial, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    StepIntegrableCondition.move (back hvImpl) (back hc) hy

theorem subringTop (B : FamElimInrDepNilData) : B.subringInProof_3 (B.top W) ∧ B.subringInProof_3 (B.existsCharZeroIsAlgClosed W) := by
  simp only [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.topEqSubmoduleSize, FamElimInrDepNilData.existsCharZeroIsAlgClosed, inv_smul_smul, entropyFiltration, setoidIdentity, negCoordinateFiltration]
  exact ⟨moveIdentity_4 (PartitionPath.zeroLeOneMove le_rfl), moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top)⟩

theorem ArithmeticCondition.symm {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.ArithmeticCondition B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem ArithmeticCondition.topIdentity {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.existsCharZeroIsAlgClosed W = B₁.existsCharZeroIsAlgClosed W ⊞₂ B₂.existsCharZeroIsAlgClosed W ∧ B₁.existsCharZeroIsAlgClosed W = B₂.top W ⊞₂ B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : FamElimInrDepNilData} {I : Finset MixedAlphabetIndex} (hvImpl : C.existsArithmeticAbelianHeights = ({ g := g, I := I } : FamElimInrDepNilData).existsArithmeticAbelianHeights) :
      C.top W = g • entropyFiltration W (submoduleSize I) := by simp only [FamElimInrDepNilData.top, hvImpl]; exact FamElimInrDepNilData.topEqSubmoduleSize _
  have neg {C : FamElimInrDepNilData} {I : Finset MixedAlphabetIndex} (hc : C.evalEqFderiv = ({ g := g, I := I } : FamElimInrDepNilData).evalEqFderiv) :
      C.existsCharZeroIsAlgClosed W = g • negCoordinateFiltration W I := FamElimInrDepNilData.subIdentityBackEq hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, ResidueGeometry.submoduleSizeIdentity_2 hd, isometrySmulLipschitzWithEq]
  · rw [neg h', neg h₁', neg h₂', ResidueGeometry.unionIdentity_2 hd, isometrySmulLipschitzWithEq]
  · rw [neg h₁', top h₂, neg h', ResidueGeometry.unionIdentity hd, isometrySmulLipschitzWithEq]

theorem ArithmeticCondition.on {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B₁.subringInProof_3 y) : B.subringInProof_3 y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (subringIff_2 h h' y).2 fun k I' hr hdis =>
    (subringIff_2 h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem ArithmeticCondition.existsMvPolynomialAeval {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B.subalgebraMvPolynomial W y) :
    B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (FamElimInrDepNilData.iffSubringTopSubring h₁ h₁' y).2
    (StepIntegrableCondition.mono ((FamElimInrDepNilData.iffSubringTopSubring h h' y).1 hy) Finset.subset_union_left)

theorem isClosedInProof_4 (B : FamElimInrDepNilData) : SmulBoxSpanDisjointUnionRightData {y | B.subalgebraMvPolynomial W y} ∧ IsClosed {y | B.subalgebraMvPolynomial W y} := by
  obtain ⟨cone, closed⟩ := isClosedInProof_5 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (valueEqZero_4 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (sMulCommClassGe W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (isometrySmulLipschitzWithEq B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem matrixIff_37 {B : FamElimInrDepNilData} {y : W.M.F}
    (h : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize B.I)) (negCoordinateFiltration W B.I) (B.g⁻¹ • y)) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y := by
  have existsMatrixFull := indStep B.g h
  rwa [smul_inv_smul, ← FamElimInrDepNilData.topEqSubmoduleSize] at existsMatrixFull

theorem lamInProof_4 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subalgebraMvPolynomial W y) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  matrixIff_37 fun a => submoduleSize_5 (h a)

end FamElimInrDepNilData

variable [W.IsDense]

theorem FamElimInrDepNilData.ArithmeticCondition.subringIffSubmoduleMatrix {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B₂.subringInProof_3 y) :
    B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (FamElimInrDepNilData.iffSubringTopSubring h₁ h₁' y).2 (RenamingDisjointCondition.existsMvPolynomialAeval ((FamElimInrDepNilData.subringIff_2 h₂ h₂' y).1 hy) hd)

theorem IsFixedByStabilizer.existsMvPolynomialAeval {Z : MixedSampleSpace → Γ} {y : W.M.F} (h : IsFixedByStabilizer Z y) {B : FamElimInrDepNilData} (hZImpl : B.LocSetoidCondition Z) : B.subalgebraMvPolynomial W y := by
  obtain ⟨⟨J, hJImpl⟩, hle⟩ := ExportDependsOnTheory.moveIdentity_10 B ▸ ExportDependsOnTheory.moveLoc_3 hZImpl B.g⁻¹
  have dep : DependsOn (moveVar B.g⁻¹ Z) ((J \ B.I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    dependsOnIffElimInr.2 (show coordinatePartition (J \ B.I) ≤ _ from
      valuationBoundIdentity_8 J B.I ▸ sup_le (dependsOnIffElimInr.1 hJImpl) hle)
  exact RenamingDisjointCondition.existsMvPolynomialAeval (fun k I' hr hdis =>
    IsFixedByStabilizer.smul h B.g⁻¹ k (Renaming.zIdentity_2 hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem FamElimInrDepNilData.topInProof_3 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  FamElimInrDepNilData.matrixIff_37 (RenamingDisjointCondition.comapBound h)

theorem FamElimInrDepNilData.matrixIdentity_74 {B : FamElimInrDepNilData} {x y : W.M.F} (hx : B.subringInProof_3 x) (hy : B.subringInProof_3 y) :
    conePairing (B.top W) (x ⊞₂ y) = conePairing (B.top W) x + conePairing (B.top W) y :=
  L2Filtration.IsOpposite.matrixIdentity_15 (FamElimInrDepNilData.topInProof B) (FamElimInrDepNilData.topInProof_3 hx) (FamElimInrDepNilData.topInProof_3 hy)

theorem matrixIdentity_74 [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {x y : W.M.F} (hx : IsFixedByStabilizer E x)
    (hy : IsFixedByStabilizer E y) :
    conePairing (entropyFiltration W E) (x ⊞₂ y) = conePairing (entropyFiltration W E) x + conePairing (entropyFiltration W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hE <| indepInProof
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← FamElimInrDepNilData.Is.top hB]
  exact FamElimInrDepNilData.matrixIdentity_74 (IsFixedByStabilizer.on hx hB.ge) (IsFixedByStabilizer.on hy hB.ge)

end ArithmeticProofFramework.ResidueGeometry
