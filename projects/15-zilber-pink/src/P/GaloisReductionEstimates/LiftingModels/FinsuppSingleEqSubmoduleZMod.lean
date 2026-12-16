module

public import P.GaloisReductionEstimates.LiftingModels.SubmoduleZModEqMatrix

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (existsCharZeroIsAlgClosed)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

private def spanSubmoduleZMod_2 (D : PrimeDigitModel W) (η l : ℝ) (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (boxSum t (fun a => mvPolynomialEqAeval G (a ≠ i) (evenForm (column g a))) ⊞₂ boxSum t fun a => offWindowHighDigits D η l j (evenForm (column 1 a))) ⊞₂
    negCoordinateFiltration W (imageInjective (p ^ (j + 1)) evenEmbedding t)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j}
  (hG : IsGoodRule D η l j G) {g : stableGLModPow p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem submoduleMatrixGtSubmoduleZMod_2 (hi : i ∈ t) (hsupp : ∀ m, (column g m).support ⊆ {m, i}) :
    IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum t fun m => mvPolynomialEqAeval G (m ≠ i) (evenForm (column g m))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum t fun m => offWindowHighDigits D η l j (evenForm (column (1 : stableGLModPow p j) m))) :=
  ⟨(matrixConditionGtSubmoduleZMod h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (matrixConditionGtSubmoduleZMod_2 h hG (1 : stableGLModPow p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem insertIdentity_5 (hi : i ∈ t) (hsupp : ∀ m, (column g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : column g a = basisVec a) : spanSubmoduleZMod_2 D η l G g i (insert a t) = spanSubmoduleZMod_2 D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨hSubmoduleMatrixEqFam, hDerivationEqZero⟩ := submoduleMatrixGtSubmoduleZMod_2 h hG hi hsupp
  have hPowLeQ_3 : IsUniformLocal (evenForm (basisVec a : VectorModPow p j)) := by simpa [column] using submoduleZModFinrankIdentity_3 (1 : stableGLModPow p j) a
  have logHeightInProof_10 : entropyFiltration W (evenForm (basisVec a : VectorModPow p j)) = entropyFiltration W (submoduleSize {coordIndex (p ^ (j + 1)) (evenEmbedding a)}) := by
    have e := topEqFinrankIdentity_2 (W := W) evenEmbedding (1 : stableGLModPow p j) a
    rwa [show matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) a = FamElimInrDepNilData.cardLeMul {coordIndex (p ^ (j + 1)) (evenEmbedding a)} by
      unfold matrixZModSubgroupZMod FamElimInrDepNilData.cardLeMul; rw [map_one], topEqSubmoduleSize_2, eq_comm] at e
  have hdis : Disjoint (imageInjective (p ^ (j + 1)) evenEmbedding t) {coordIndex (p ^ (j + 1)) (evenEmbedding a)} := by
    rw [Finset.disjoint_singleton_right, imageInjective, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((evenEmbedding.injective (by simpa [coordIndex] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : imageInjective (p ^ (j + 1)) evenEmbedding t ⊆ imageInjective (p ^ (j + 1)) evenEmbedding (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.eqvReflInd h
  unfold spanSubmoduleZMod_2
  rw [(submoduleZModGt_2 h hG g (insert a t) (fun m => m ≠ i)).insertUpdate ha, iteEqLeftIteEqRightEq G hai, hfr,
    (flatMem (linearIndependentZMod (1 : stableGLModPow p j) (insert a t))
      fun m _ => detMemS h hG (submoduleZModFinrankIdentity_3 1 m)).insertUpdate ha, show column (1 : stableGLModPow p j) a = basisVec a from rfl,
    unionIdentity hdis,
    show imageInjective (p ^ (j + 1)) evenEmbedding t ∪ {coordIndex (p ^ (j + 1)) (evenEmbedding a)} = imageInjective (p ^ (j + 1)) evenEmbedding (insert a t) by
      rw [imageInjective, imageInjective, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    elimSubmoduleSizeEq ((isClosedInProof _).1.box _ ((hSubmoduleMatrixEqFam.renamingZIdentity (dependsOnSubmoduleSize _)).mono hsub) _
      ((hDerivationEqZero.renamingZIdentity (dependsOnSubmoduleSize _)).mono hsub)) (by
      rw [← logHeightInProof_10]
      exact (submoduleInProof_64.eqv.aevalEqU hPowLeQ_3).renamingZIdentity (dependsOnImageInjective evenEmbedding (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(distIdentity_2 (indepRangeImage ha) (hf.isCentered _ hPowLeQ_3) (detMemS h hG hPowLeQ_3).1
      (by rw [hG.indIndepEq h hPowLeQ_3]; exact submoduleInProof_64.isCentered _ hPowLeQ_3)
      (hf.eqv.aevalEqU hPowLeQ_3) (detMemS h hG hPowLeQ_3).2 hSubmoduleMatrixEqFam hDerivationEqZero).2.2, hG.indIndepEq h hPowLeQ_3, logHeightInProof_10, boxMidIdentityEq]

private theorem unionIdentity_15 (hi : i ∈ t) (hsupp : ∀ m, (column g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, column g m = basisVec m) (u : Finset ℕ) (hu : Disjoint u t) :
    spanSubmoduleZMod_2 D η l G g i (t ∪ u) = spanSubmoduleZMod_2 D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, insertIdentity_5 h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem onePointLinearMapEq {φ : FpDual p} (hi : i ∈ t) (hsupp : ∀ m, (column g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, column g m = basisVec m)
    (sumBound : ∀ d, t ⊆ Finset.range d →
      IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ coordSubspace p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : hyperplaneFiltrationAt D η l G 1 φ d = spanSubmoduleZMod_2 D η l G g i t := by
  have hz : subspaceFiltration G (LinearMap.ker φ ⊓ coordSubspace p d) d =
      boxSum (Finset.range d) fun a => mvPolynomialEqAeval G (a ≠ i) (evenForm (column g a)) := by
    rw [onePointIdentity_3 h hG (sumBound d ht), spanIdentity_24]
    refine spanIdentity fun m hm => ?_
    by_cases e : m = i
    · rw [addIdentity_53 G (by simp [e]), addIdentity_53 G (by simp [e])]
    · rw [iteEqLeftIteEqRightEq G (Finset.mem_erase.2 ⟨e, hm⟩), iteEqLeftIteEqRightEq G e]
  have hy : hyperplaneFiltrationAt D η l G 1 φ d = spanSubmoduleZMod_2 D η l G g i (Finset.range d) := by
    show subspaceFiltration G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [elimSubmoduleSizeEq (rangeImageOnePoint h hG inf_le_right)
      ((submoduleMatrixGtSubmoduleZMod_2 h hG (ht hi) hsupp).2.renamingZIdentity (dependsOnSubmoduleSize _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, unionIdentity_15 h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end SupportSingleSubsetIsDenseTheory

open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j}
  (hG : IsGoodRule D η l j G) {d : ℕ}

include h hG

variable {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ)

include hφ

theorem finsuppSingleIdentity (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    hyperplaneFiltration D η l G φ = hyperplaneFiltrationAt D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, sumBound⟩ := existsSubgroupZModFinsupp (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      hyperplaneFiltrationAt D η l G 1 φ e = spanSubmoduleZMod_2 D η l G g i t := fun e he => onePointLinearMapEq h hG hi hsupp hoff sumBound
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [hyperplaneFiltration, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem matrixConditionEqImage : IsPolarToInvariants (hyperplaneFiltration D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    RenamingDisjointCondition (s.image fun i => coordIndex (p ^ (j + 1)) (evenEmbedding i)) (hyperplaneFiltration D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, sumBound⟩ := existsSubgroupZModFinsupp (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [finsuppSingleIdentity h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have hvImpl := supportSubsetRange h hG (submoduleEqElim d : stableGL.ActsBelow (1 : stableGLModPow p j) d)
    have hK : LinearMap.ker φ ⊓ coordSubspace p d ≤ coordSubspace p d := inf_le_right
    have := (matrixCondition_5 hvImpl.1 ⟨(matrixNonneg_2 h hG le_rfl).1, _, rangeImageOnePoint h hG le_rfl⟩
      ⟨hvImpl.2.1, _, hvImpl.2.2.1⟩ (matrixNonneg_2 h hG hK).1 (hvImpl.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨hSubmoduleMatrixEqFam, hDerivationEqZero⟩ := SupportSingleSubsetIsDenseTheory.submoduleMatrixGtSubmoduleZMod_2 h hG hi hsupp
    have hc := (isClosedInProof (X := W.M.F) (imageInjective (p ^ (j + 1)) evenEmbedding t)).1
    rw [onePointLinearMapEq h hG hi hsupp hoff sumBound htd]
    exact (hc.box _ (hc.box _ (hSubmoduleMatrixEqFam.renamingZIdentity (dependsOnSubmoduleSize _)) _ (hDerivationEqZero.renamingZIdentity (dependsOnSubmoduleSize _))) _
      (DupNamespaceIsDenseTheory.leTopMatrixCondition _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem matrixEqZero_35 : ∀ᶠ d in atTop, conePairing (coordBoxSum G d) (hyperplaneFiltration D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [finsuppSingleIdentity h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have hvImpl := supportSubsetRange h hG (submoduleEqElim d : stableGL.ActsBelow (1 : stableGLModPow p j) d)
  have hGenEqValuationLeOneIff : L2Filtration.PairingsCancelOnSteps (Vf G d) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d) (coordBoxSum G d) := by
    rw [← onePointEqRangeRenaming h hG]; exact hvImpl.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := hvImpl.1.iffStepAddComm.1 hGenEqValuationLeOneIff
  unfold RadialMetricAction.IdealIndRenameBindData at hp
  show conePairing (coordBoxSum G d) (subspaceFiltration G _ d ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d) = 0
  rw [hvImpl.1.symm.matrixBound (hvImpl.2.2.2.1 _ d inf_le_right le_rfl).symm hGenEqValuationLeOneIff.symm, ← hp, Vf, ← onePointEqRangeRenaming h hG,
    (matrixEqFinrank h hG bot_le inf_le_right).1, (matrixEqFinrank h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem finsuppSingleEqSubmoduleZMod (i : ℕ) : hyperplaneFiltration D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evenForm (basisVec i)) ⊞₂ (offWindowHighDigits D η l j (evenForm (basisVec i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) := by
  have hφ : IsNonzeroFinitelySupported p (Finsupp.lapply i : FpDual p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, sumBound⟩ := existsSubgroupZModFinsupp (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [finsuppSingleIdentity h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    onePointLinearMapEq h hG hi' hsupp hoff sumBound
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : IsUniformLocal (evenForm (basisVec i : VectorModPow p j)) := by simpa [column] using submoduleZModFinrankIdentity_3 (1 : stableGLModPow p j) i
  have hDepPos_3 : DependsOn (evenForm (basisVec i : VectorModPow p j)) (imageInjective (p ^ (j + 1)) evenEmbedding {i} : Set MixedAlphabetIndex) :=
    dependsOnImageInjective evenEmbedding Finsupp.support_single_subset
  rw [show (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W = negCoordinateFiltration W (imageInjective (p ^ (j + 1)) evenEmbedding {i}) by
      rw [FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod, map_one, one_smul, imageInjective, Finset.image_singleton],
    elimSubmoduleSizeEq ((hG.matrixGtIndicatorBase h j.le_succ).1.eqv.aevalEqU hU |>.renamingZIdentity hDepPos_3)
      ((detMemS h hG hU).2.renamingZIdentity hDepPos_3),
    spanSubmoduleZMod_2, spanIdentity_8, spanIdentity_8, addIdentity_53 G (not_not.2 rfl), hfr]
  rfl

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
