module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisReductionEstimates.RationalPointHeights.DistLeMul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.DistSmulAddRightCancelTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem distLeMul_99 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : FamImpl w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (FamImpl.filterLocal θ) y δ) {I : Finset MixedAlphabetIndex} (E : MixedSampleSpace → Γ)
    (hE : IsUniformLocal E) (dependsOnInProof_18 : (FamElimInrDepNilData.cardLeMul I).Is E) :
    dist (y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I)
      (projFixedByStabilizer E (y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, dependsOnInProof_17⟩ := finsuppIdentity G I
  have hDependsOnIdentity_18 : DependsOn E (I : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 dependsOnInProof_18
  have hDependsOnIdentity_19 : DependsOn A (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 dependsOnInProof_17
  have hEAImpl : IsUniformLocal (pairVariables E A) := indepIff.2 ⟨hE, hA, indepInProof hDependsOnIdentity_18 hDependsOnIdentity_19 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have hDependsOn : IsUniformLocal (f ∘ pairVariables E A) := LevelLift.equivOfBijective hEAImpl hf
  have hDepPos_3 : DependsOn (pairVariables E A) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro x x' hxx
    have h1 : E x = E x' := hDependsOnIdentity_18 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := hDependsOnIdentity_19 fun i hi => hxx i (by simp [hi])
    simp [pairVariables, h1, h2]
  have hDependsOnIdentity : DependsOn (f ∘ pairVariables E A) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [hDepPos_3 hxx]
  obtain ⟨ς, renamingInProof_10, hConjBoth⟩ := conj hDepPos_3 hDependsOnIdentity (ExportDependsOnTheory.bothInProof hEAImpl hDependsOn)
  have hLocIdentity_71 : moveVar ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun hConjBoth ω)
  have hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun hConjBoth ω)
  have hMulLeExp_5 : IsUniformLocal (fun o => (A o, E o)) :=
    indepIff.2 ⟨hA, hE, indepInProof hDependsOnIdentity_19 hDependsOnIdentity_18 hIJ.symm⟩
  have hLe := h.2 A E hMulLeExp_5
  have hvImpl : ς • ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E) =
      (FamImpl.filterLocal θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [isometrySmulLipschitzWithEq, (FamImpl.filterLocal θ).eqv ς A hA, y.eqv ς E hE, hLocIdentity_71, hLocEqAdd_2]
  have hdist : dist (ς • ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E)) ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [hvImpl, dist_comm]
    exact hLe
  have subringInProof_508 : RenamingDisjointCondition I (y.Y E) := IsFixedByStabilizer.renamingZIdentity (y.fix E hE) hDependsOnIdentity_18
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer A (entropyFiltration w.A.toGaussianGeometry A) := by
    have := (FamImpl.filterLocal (w := w) (Γ := G) 1).fix A hA
    simpa [FamImpl.filterLocal] using this
  have hSubringEqAdd : (FamElimInrDepNilData.cardLeMul (I ∪ J)).subringInProof_3 (y.Y E) := by
    show RenamingDisjointCondition (I ∪ J) ((1 : mixedRenamingGroup)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact subringInProof_508.mono Finset.subset_union_left
  have hSubringIdentity_17 : (FamElimInrDepNilData.cardLeMul (I ∪ J)).subringInProof_3 (entropyFiltration w.A.toGaussianGeometry A) := by
    show RenamingDisjointCondition (I ∪ J) ((1 : mixedRenamingGroup)⁻¹ • entropyFiltration w.A.toGaussianGeometry A)
    rw [inv_one, one_smul]
    exact (IsFixedByStabilizer.renamingZIdentity hSubmoduleMatrixIdentity hDependsOnIdentity_19).mono Finset.subset_union_right
  have hneg : negCoordinateFiltration w.A.toGaussianGeometry I = entropyFiltration w.A.toGaussianGeometry A ⊞₂ negCoordinateFiltration w.A.toGaussianGeometry (I ∪ J) :=
    LevelLift.GeneralPositionImpl.unionIdentity ⟨hA, dependsOnInProof_17⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I =
      ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E) ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry (I ∪ J) := by
    have key := LevelLift.boxIdentityElimEq hSubringEqAdd hSubringIdentity_17 θ
    simp only [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul, one_smul] at key
    rw [hneg, key, boxMidIdentityEq (y.Y E)]
    rfl
  have homogeneousComponentMemMove : dist (ς • (y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I)) (y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I) ≤ δ := by
    rw [hu0, isometrySmulLipschitzWithEq, smul_comm ς θ, UnionSdiffOfSubsetDisjointSdiffTheory.oneSmulEq_3 renamingInProof_10]
    calc _ ≤ dist (ς • ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E)) ((FamImpl.filterLocal θ).Y A ⊞₂ y.Y E) +
          dist (θ • negCoordinateFiltration w.A.toGaussianGeometry (I ∪ J)) (θ • negCoordinateFiltration w.A.toGaussianGeometry (I ∪ J)) := distBound _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have hlive : RenamingDisjointCondition I (y.Y E ⊞₂ θ • negCoordinateFiltration w.A.toGaussianGeometry I) :=
    (isClosedInProof I).1.box _ subringInProof_508 _ ((isClosedInProof I).1.smul θ _ (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition I))
  exact FamilyOperations.distLeMul_66 hIJ dependsOnInProof_18 hA hDependsOnIdentity_19 hι renamingInProof_10 hLocIdentity_71 hLocEqAdd_2 hlive homogeneousComponentMemMove

theorem distLeMul_80 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : FamImpl w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (FamImpl.filterLocal θ) y δ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    ∃ B : FamElimInrDepNilData, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (projFixedByStabilizer X (y.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  obtain ⟨E, I, -, hE, dependsOnInProof_18⟩ := finsuppIdentity Γ (∅ : Finset MixedAlphabetIndex)
  obtain ⟨g, hSubmoduleSubfieldIdentity_2, -⟩ := ExportDependsOnTheory.locEqMove_2 hB₀ dependsOnInProof_18 hX hE
  subst hSubmoduleSubfieldIdentity_2
  refine ⟨FamElimInrDepNilData.move g (FamElimInrDepNilData.cardLeMul I), ExportDependsOnTheory.moveLoc dependsOnInProof_18 g, ?_⟩
  have hneg : (FamElimInrDepNilData.move g (FamElimInrDepNilData.cardLeMul I)).existsCharZeroIsAlgClosed w.A.toGaussianGeometry = g • negCoordinateFiltration w.A.toGaussianGeometry I := by
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← isometrySmulLipschitzWithEq, ← locIdentity_3, _root_.dist_smul]
  exact distLeMul_99 hι h E hE dependsOnInProof_18

end ArtinLSeries.Filter.DistSmulAddRightCancelTheory
