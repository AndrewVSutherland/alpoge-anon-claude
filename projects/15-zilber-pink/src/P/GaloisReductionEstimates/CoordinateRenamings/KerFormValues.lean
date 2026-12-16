module

public import P.GaloisReductionEstimates.CoordinateRenamings.ResidueGaussianGeometry

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (cardLeMul subIdentityBackEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (leAntisymmSetoidBoundEq entropyFiltration_pair_and_orthogonal_of_indep FpDual IsSupportedBelow IsPolarToInvariants RenamingDisjointCondition)
export _root_.ArithmeticProofFramework.ResidueGeometry (Loc matrixCondition_5 submoduleSize coordVar dependsOnIffElimInr submoduleMatrix_3)
export _root_.ArithmeticProofFramework.ResidueGeometry (linearForm formEqSym finsuppEqCoord locIdentity matrixCondition matrixCondition_6)
export _root_.ArithmeticProofFramework.ResidueGeometry (indepInProof moveIdentity_4 negCoordinateFiltration unionIdentity coordIndex submoduleSize_3)
export _root_.ArithmeticProofFramework.ResidueGeometry (pairVariables)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (renamingZIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def kerFormValues (ι : ℕ ↪ ℕ) (i : ℕ) (φ : FpDual p) : MixedSampleSpace → ({d : FpSpace p // IsSupportedBelow p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => linearForm p ι d.1 ω

namespace DupNamespaceIsDenseTheory

private theorem submoduleMatrixRenamingZIdentity {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) : RenamingDisjointCondition I (entropyFiltration W Z) :=
  IsFixedByStabilizer.renamingZIdentity (submoduleMatrix_3 ⟨I, hZImpl⟩) hZImpl

theorem logHeightLeLog : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem submoduleSizeIdentity_11 [W.IsDense] {Γ : Type} {Z : MixedSampleSpace → Γ} {I J : Finset MixedAlphabetIndex}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (hd : Disjoint I J) :
    entropyFiltration W (pairVariables Z (submoduleSize J)) ⊞₂ negCoordinateFiltration W (I ∪ J) = entropyFiltration W Z ⊞₂ negCoordinateFiltration W I := by
  have hIdealIdentity := (dependsOnIffElimInr.2 le_rfl : DependsOn (submoduleSize J) (J : Set MixedAlphabetIndex))
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof hZImpl hIdealIdentity hd)).1, unionIdentity hd]
  exact L2Filtration.IsOpposite.elimShiftEq (submoduleSize_3 (W := W) (I ∪ J)).symm
    (submoduleMatrixRenamingZIdentity (hZImpl.mono (Finset.coe_subset.2 Finset.subset_union_left))).comapBound.symm
    (submoduleMatrixRenamingZIdentity (hIdealIdentity.mono (Finset.coe_subset.2 Finset.subset_union_right))).comapBound.symm

theorem oneSmulEq {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (FamElimInrDepNilData.subIdentityBackEq (B := ⟨g, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) hg.valuationBoundIdentity.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)

def cardLeMul (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex := s.image fun l => coordIndex p (ι l)

def formsImpl (S : Set (FpSpace p)) : MixedSampleSpace → (S → ZMod p) := fun ω d => linearForm p ι d.1 ω

def hyp (s : Finset ℕ) (φ : FpDual p) : Set (FpSpace p) := {d | d.support ⊆ s ∧ φ d = 0}

def LowStepFtopData (s : Finset ℕ) (φ : FpDual p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0

def formsInProof_2 (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : FpDual p) : W.M.F :=
  entropyFiltration W (formsImpl ι (hyp s φ)) ⊞₂ negCoordinateFiltration W (cardLeMul p ι s)

theorem finsuppEqZero {i : ℕ} {φ : FpDual p} :
    LowStepFtopData (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [LowStepFtopData, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem unionIdentity_10 (s t : Finset ℕ) : cardLeMul p ι (s ∪ t) = cardLeMul p ι s ∪ cardLeMul p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem disjointInProof_4 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (cardLeMul p ι s) (cardLeMul p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem evalIdentity_11 (d : FpSpace p) (ω : MixedSampleSpace) :
    linearForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coordVar p (ι l) ω) d := rfl

theorem coordIff {l : ℕ} {ω ω' : MixedSampleSpace} :
    coordVar p l ω = coordVar p l ω' ↔ ω (coordIndex p l) = ω' (coordIndex p l) := by
  have hs : CoordinateAlphabet.size (coordIndex p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel logHeightLeLog
  unfold coordVar
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (coordIndex p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (coordIndex p l)).isLt hs), Fin.val_inj]

theorem submoduleSizeIffCoord {s : Finset ℕ} {ω ω' : MixedSampleSpace} :
    submoduleSize (cardLeMul p ι s) ω = submoduleSize (cardLeMul p ι s) ω' ↔ ∀ l ∈ s, coordVar p (ι l) ω = coordVar p (ι l) ω' := by
  refine ⟨fun h l hl => coordIff.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact coordIff.1 (h l hl)

variable {ι}

theorem finsuppSumCongrEq {d : FpSpace p} {ω ω' : MixedSampleSpace}
    (h : ∀ l ∈ d.support, coordVar p (ι l) ω = coordVar p (ι l) ω') : linearForm p ι d ω = linearForm p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem dependsOnInProof_8 {d : FpSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (linearForm p ι d) (cardLeMul p ι s : Set MixedAlphabetIndex) := fun _ _ h' => finsuppSumCongrEq fun _ hl =>
  coordIff.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem locInProof_8 (d : FpSpace p) : Loc (linearForm p ι d) := ⟨_, dependsOnInProof_8 (subset_refl _)⟩

theorem dependsOnForms (s : Finset ℕ) (φ : FpDual p) :
    DependsOn (formsImpl ι (hyp s φ)) (cardLeMul p ι s : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun d => dependsOnInProof_8 d.2.1 h

theorem evalIdentityLinearMapEq {S : Set (FpSpace p)} {ω ω' : MixedSampleSpace} (h : ∀ d ∈ S, linearForm p ι d ω = linearForm p ι d ω')
    {d : FpSpace p} (hd : d ∈ Submodule.span (ZMod p) S) : linearForm p ι d ω = linearForm p ι d ω' := by
  rw [evalIdentity_11, evalIdentity_11]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← evalIdentity_11, ← evalIdentity_11]; exact h x hx) hd

theorem formsIdentity_2 {S : Set (FpSpace p)} {d : FpSpace p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : entropyFiltration W (formsImpl ι S) = entropyFiltration W (linearForm p ι d) :=
  leAntisymmSetoidBoundEq (fun _ _ hω => funext fun x => evalIdentityLinearMapEq (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem valueEqZero_129 {φ : FpDual p} {d : FpSpace p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem formsIdentity_4 {s t : Finset ℕ} {φ : FpDual p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    entropyFiltration W (formsImpl ι (hyp (s ∪ t) φ)) = entropyFiltration W (pairVariables (formsImpl ι (hyp s φ)) (submoduleSize (cardLeMul p ι t))) := by
  apply leAntisymmSetoidBoundEq
  · intro ω ω' hω
    simp only [pairVariables, Prod.mk.injEq] at hω
    funext ⟨d, dependsOnInProof_19, hDifferentiableAtEqDifferentiable_2⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (dependsOnInProof_19 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, valueEqZero_129 fun l hl => h l (hd₂ hl), add_zero, hDifferentiableAtEqDifferentiable_2] at this
    show linearForm p ι d ω = linearForm p ι d ω'
    rw [← hsplit, congrFun (formEqSym ι _ _) ω, congrFun (formEqSym ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (finsuppSumCongrEq fun l hl => (submoduleSizeIffCoord ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [pairVariables, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, hDifferentiableAtEqDifferentiable_2⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, hDifferentiableAtEqDifferentiable_2⟩,
      (submoduleSizeIffCoord ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [formsImpl, finsuppEqCoord] using this

theorem formsEqLoc (g : mixedRenamingGroup) (s : Finset ℕ) (φ : FpDual p) :
    g • formsInProof_2 W ι s φ = entropyFiltration W (moveVar g (formsImpl ι (hyp s φ))) ⊞₂ g • negCoordinateFiltration W (cardLeMul p ι s) := by
  rw [formsInProof_2, isometrySmulLipschitzWithEq, locIdentity g ⟨_, dependsOnForms s φ⟩]

theorem locRenamingZIdentity {d : FpSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    RenamingDisjointCondition (cardLeMul p ι s) (entropyFiltration W (linearForm p ι d)) := submoduleMatrixRenamingZIdentity (dependsOnInProof_8 h)

theorem formsInProof_5 (s : Finset ℕ) (φ : FpDual p) :
    RenamingDisjointCondition (cardLeMul p ι s) (entropyFiltration W (formsImpl ι (hyp s φ))) := submoduleMatrixRenamingZIdentity (dependsOnForms s φ)

theorem leTopMatrixCondition (I : Finset MixedAlphabetIndex) : RenamingDisjointCondition I (negCoordinateFiltration W I) :=
  moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top)

theorem matrixCondition_11 (I : Finset MixedAlphabetIndex) : IsPolarToInvariants (negCoordinateFiltration W I) := matrixCondition_6 ⟨I, PartitionPath.submoduleCondition_2 le_top⟩

theorem formsInProof_3 (s : Finset ℕ) (φ : FpDual p) : RenamingDisjointCondition (cardLeMul p ι s) (formsInProof_2 W ι s φ) := by
  intro g I' hg hdis
  rw [formsInProof_2, isometrySmulLipschitzWithEq, formsInProof_5 s φ g I' hg hdis, leTopMatrixCondition _ g I' hg hdis]

variable [W.IsDense]

theorem matrixConditionForms (s : Finset ℕ) (φ : FpDual p) : IsPolarToInvariants (formsInProof_2 W ι s φ) := by
  set I := cardLeMul p ι s
  have hI := (dependsOnIffElimInr.2 le_rfl : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex))
  simpa [formsInProof_2] using (matrixCondition_5 (submoduleSize_3 (W := W) I) ⟨matrixCondition ⟨I, hI⟩, I, submoduleMatrixRenamingZIdentity hI⟩
    ⟨matrixCondition_11 I, I, leTopMatrixCondition I⟩ (matrixCondition ⟨_, dependsOnForms s φ⟩)
    (formsInProof_5 s φ).comapBound 1).2

theorem formsIdentity {s t : Finset ℕ} {φ : FpDual p} (hs : LowStepFtopData s φ) (ht : LowStepFtopData t φ) :
    formsInProof_2 W ι s φ = formsInProof_2 W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, LowStepFtopData s φ → formsInProof_2 W ι (s ∪ t) φ = formsInProof_2 W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, formsInProof_2, formsInProof_2,
      formsIdentity_4 fun l hl => hs l (Finset.mem_sdiff.1 hl).2, unionIdentity_10,
      submoduleSizeIdentity_11 (dependsOnForms _ φ) (disjointInProof_4 ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
