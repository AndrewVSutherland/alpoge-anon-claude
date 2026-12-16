module

public import P.GaloisReductionEstimates.LiftingModels.RangeRenamingGtRange

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (subalgebraMvPolynomial)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (elimConditionDisjointRight)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (existsMvPolynomialAeval)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
export _root_.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData (spanInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixConditionMembership spanIdentity_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.SubmoduleTopMatrixConditionFixData
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.SubmoduleTopMatrixConditionFixData (symm)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.SubmoduleTopMatrixConditionFixData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (matrixConditionSubmodule)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j d : ℕ}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

theorem submoduleSize_6 [W.IsDense] {I : Finset MixedAlphabetIndex} {y : W.M.F} (hy : RenamingDisjointCondition I y) :
    RadialMetricAction.IdealIndRenameBindData (negCoordinateFiltration W I) (entropyFiltration W (submoduleSize I)) y := by
  have hk := FamElimInrDepNilData.topInProof_3 (W := W) (subringIff_3.2 hy)
  rw [topEqSubmoduleSize_2, oneSmulSubringEq] at hk
  exact ((submoduleSize_3 I).iffStepAddComm.1 hk).symm

theorem spanRangeEqZero (I : Finset MixedAlphabetIndex) : negCoordinateFiltration W I ⊞₂ entropyFiltration W (submoduleSize I) = 0 :=
  (submoduleSize_3 I).symm

theorem elimSubmoduleSizeEq [W.IsDense] {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hx : RenamingDisjointCondition I x)
    (hy : RenamingDisjointCondition I y) : x ⊞₂ (y ⊞₂ negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ negCoordinateFiltration W I :=
  (RadialMetricAction.IdealIndRenameBindData.elimInProof (spanRangeEqZero I) (submoduleSize_6 hx) (submoduleSize_6 hy)).symm

theorem spanIdentity_99 {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) : (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W =
    boxSum ((Finset.range d).erase i) (fun i' => entropyFiltration W (evenForm (column g i'))) ⊞₂
      negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({coordIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset MixedAlphabetIndex)
      (imageInjective (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, imageInjective, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (evenEmbedding.injective (by simpa [coordIndex] using congrArg Prod.snd e))
  have hunImpl : ({coordIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset MixedAlphabetIndex) ∪
      imageInjective (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i) = coordIndices (p ^ (j + 1)) evenEmbedding d := by
    rw [← Finset.insert_eq, coordIndices]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (stableGLToRenaming _ evenEmbedding g) • negCoordinateFiltration W {coordIndex (p ^ (j + 1)) (evenEmbedding i)} = _
  rw [unionIdentity hdis, hunImpl, isometrySmulLipschitzWithEq, matrixZModEqSpan]
  exact congrArg _ (DupNamespaceIsDenseTheory.oneSmulEq (renamingMatrixZMod evenEmbedding hq hg))

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j}
  (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}

include h hG

theorem detMemS {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsPolarToInvariants (offWindowHighDigits D η l j L) ∧ IsFixedByStabilizer L (offWindowHighDigits D η l j L) :=
  ⟨(IsGoodRule.subalgebraMatrixMatrix h hG).isCentered L hL, Eqv.aevalEqU (IsGoodRule.subalgebraMatrixMatrix h hG).eqv hL⟩

theorem topMatrixCondition {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : SubmoduleTopMatrixConditionFixData L (lowDigitExtension G L) (offWindowHighDigits D η l j L) :=
  ⟨(IsGoodRule.eqvReflInd h hG).isCentered L hL, (detMemS h hG hL).1,
    by rw [IsGoodRule.indIndepEq h hG hL]; exact submoduleInProof_64.isCentered L hL, Eqv.aevalEqU (IsGoodRule.eqvReflInd h hG).eqv hL,
    (detMemS h hG hL).2⟩

theorem matrixConditionGtSubmoduleZMod_2 (g : stableGLModPow p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (column g i).support ⊆ t) :
    IsPolarToInvariants (boxSum s fun i => offWindowHighDigits D η l j (evenForm (column g i))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum s fun i => offWindowHighDigits D η l j (evenForm (column g i))) :=
  ⟨(matrixConditionEqMatrix_2 (linearIndependentZMod g s) fun i _ => SubmoduleTopMatrixConditionFixData.symm (topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i))).1,
    SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed _).1 fun i hi =>
      IsFixedByStabilizer.mono (detMemS h hG (submoduleZModFinrankIdentity_3 g i)).2 (submoduleSize_2 (dependsOnImageInjective evenEmbedding (ht i hi)))⟩

theorem spanIdentity_93 (hg : stableGL.ActsBelow g d) :
    Vf G d = boxSum (Finset.range d) fun i => lowDigitExtension G (evenForm (column g i)) := by
  show subspaceFiltration G (coordSubspace p d) d = _
  rw [onePointIdentity_3 h hG (rangeInProof_15 hg), spanIdentity_24]
  exact spanIdentity fun i hi => congrFun (iteEqLeftIteEqRightEq G hi) _

theorem spanEqSubmoduleSize (hg : stableGL.ActsBelow g d) :
    Vf G d ⊞₂ boxSum (Finset.range d) (fun i => offWindowHighDigits D η l j (evenForm (column g i))) =
      entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  rw [spanIdentity_93 h hG hg, submoduleSizeEqSpan evenEmbedding hg,
    (matrixConditionEqMatrix_2 (linearIndependentZMod g _) fun i _ => topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i)).2.2]
  exact spanIdentity fun i _ => IsGoodRule.indIndepEq h hG (submoduleZModFinrankIdentity_3 g i)

theorem rangeImageOnePoint {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) (subspaceFiltration G BsImpl d) :=
  IsFixedByStabilizer.renamingZIdentity (matrixNonneg_2 h hG hB).2.1 (dependsOnSubmoduleSize _)

end SupportSingleSubsetIsDenseTheory

open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j}
  (hG : IsGoodRule D η l j G)

include h hG

private theorem rangeImageSubmoduleZMod {n : ℕ} (hn : d ≤ n) :
    FamElimInrDepNilData.subalgebraMvPolynomial W (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)) (G.up (j + 1) (evenForm (basisVec n))) := by
  have hU : IsUniformLocal (evenForm (basisVec (p := p) (j := j) n)) :=
    submoduleZMod_15 (by rw [zModEqFinsupp]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine IsFixedByStabilizer.existsMvPolynomialAeval (Eqv.aevalEqU (IsGoodRule.matrixGtIndicatorBase h hG j.le_succ).1.eqv hU)
    (ExportDependsOnTheory.elimConditionDisjointRight ?_ (dependsOnImageInjective evenEmbedding (s := {n}) ?_))
  · simp only [coordIndices, imageInjective, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := evenEmbedding.injective (by simpa [coordIndex] using congrArg Prod.snd e)
    omega
  · rw [basisVec]; exact Finsupp.support_single_subset

theorem supportSubsetRange {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) :
    L2Filtration.IsOpposite (Vf G d) (hyperplaneCorrection D η l g d) ∧ IsPolarToInvariants (hyperplaneCorrection D η l g d) ∧
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) (hyperplaneCorrection D η l g d) ∧
    (∀ BsImpl d', BsImpl ≤ coordSubspace p d → d ≤ d' → L2Filtration.PairingsCancelOnSteps (Vf G d) (hyperplaneCorrection D η l g d) (subspaceFiltration G BsImpl d')) ∧
    ∀ a : VectorModPow p j, reduceModP a ≠ 0 → a.support ⊆ Finset.range d →
      L2Filtration.PairingsCancelOnSteps (Vf G d) (hyperplaneCorrection D η l g d) (G.up (j + 1) (evenForm a)) := by
  obtain ⟨hCNImpl, hDerivationEqZero⟩ :=
    matrixConditionGtSubmoduleZMod_2 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hVfImpl : IsPolarToInvariants (Vf G d) ∧ (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).subringInProof_3 (Vf G d) :=
    ⟨(matrixNonneg_2 h hG le_rfl).1, subringIff_3.2 (rangeImageOnePoint h hG le_rfl)⟩
  have hc := aevalIdentity_5 hVfImpl ⟨hCNImpl, subringIff_3.2 (IsFixedByStabilizer.renamingZIdentity hDerivationEqZero (dependsOnSubmoduleSize _))⟩
    (by rw [topEqSubmoduleSize_2]; exact spanEqSubmoduleSize h hG hg)
  rw [oneSmulSubringEq, topEqSubmoduleSize_2] at hc; obtain ⟨ihInProof_2, hN, hon, edgeInProof_6⟩ := hc
  refine ⟨ihInProof_2, hN, subringIff_3.1 hon, fun BsImpl d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (edgeInProof_6 _ (subringIff_3.2 (rangeImageOnePoint h hG hB))).2 (by
        rw [matrixIdentity_212 h hG hB]; linarith [(matrixNonneg_2 h hG hB).2.2 _ ⟨_, hDerivationEqZero⟩])
    | succ n hn ih =>
      rw [onePointIdentity_6 h hG (hB.trans (finsuppSupportedMonoLe hn))]
      exact ihInProof_2.stepInProof ih (matrixIdentity_58 ihInProof_2 hVfImpl ⟨hN, hon⟩ (rangeImageSubmoduleZMod h hG hn)).1
  obtain ⟨g', s', i, sumBound, hi, rfl⟩ :=
    finrankIdentityEqA_2 (bot_le : (⊥ : Submodule (ZMod p) (FpSpace p)) ≤ coordSubspace p d) ha hs
  have hupImpl := IsGoodRule.matrixGtIndicatorBase h hG j.le_succ
  have hPowLeQ_3 := submoduleZModFinrankIdentity_3 g' i
  have hfix : IsFixedByStabilizer (evenForm (column g' i)) (PrimePowerFiltrationRule.up (j + 1) G (evenForm (column g' i))) := Eqv.aevalEqU hupImpl.1.eqv hPowLeQ_3
  refine (edgeInProof_6 _ (subringIff_3.2 (IsFixedByStabilizer.renamingZIdentity hfix (dependsOnImageInjective evenEmbedding hs)))).2 ?_
  have htop : RadialMetricAction.conePairing (PrimePowerFiltrationRule.up (j + 1) G (evenForm (column g' i))) (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) =
      j * windowMass η := by
    rw [submoduleSizeEqSpan evenEmbedding sumBound.1, matrixIdentity,
      (matrixIdentity_102 (linearIndependentZMod g' (Finset.range d))
        (fun i' _ => ⟨submoduleInProof_64.isCentered _ (submoduleZModFinrankIdentity_3 g' i'), Eqv.aevalEqU submoduleInProof_64.eqv (submoduleZModFinrankIdentity_3 g' i')⟩)
        (Finset.mem_range.2 hi) (SubmoduleTopMatrixConditionFixData.symm (indRangeIdentity hPowLeQ_3 ⟨hupImpl.1.isCentered _ hPowLeQ_3, hfix⟩))).1]
    exact hupImpl.2.2.2.2.1 _ hPowLeQ_3
  have hvImpl : RadialMetricAction.conePairing (Vf G d) (PrimePowerFiltrationRule.up (j + 1) G (evenForm (column g' i))) = j * windowMass η :=
    matrixEqMul_3 h hG le_rfl ha hs
  rw [htop, matrixIdentity _ (Vf G d), hvImpl]
  linarith [matrixNonneg hupImpl.1 hupImpl.2.1 hPowLeQ_3 (⟨_, hDerivationEqZero⟩ : SubmoduleMatrixSubmoduleSize _)]

theorem SupportSingleSubsetIsDenseTheory.submoduleMatrixEqRangeImage {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) c ∧
      lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W =
        (Vf G d ⊞₂ c) ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d) := by
  have hfi := fun i' => topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i')
  have adicAbvInProof : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, IsFixedByStabilizer (evenForm (column g i')) x →
      IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) x := fun i' hi' x hx =>
    IsFixedByStabilizer.mono hx (submoduleSize_2 (dependsOnImageInjective evenEmbedding (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then lowDigitExtension G (evenForm (column g i')) else entropyFiltration W (evenForm (column g i'))
  let c' := fun i' => if i' = i then 0 else offWindowHighDigits D η l j (evenForm (column g i'))
  refine ⟨boxSum (Finset.range d) c', SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(submoduleMatrixIsClosed _).1.zero, adicAbvInProof i' hi' _ (detMemS h hG (submoduleZModFinrankIdentity_3 g i')).2]
  obtain ⟨K, hK, hExpBound_11, -⟩ := matrixConditionMembership (linearIndependentZMod g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).topInProof_2, (hfi a).fix⟩,
      ⟨submoduleInProof_64.isCentered _ (submoduleZModFinrankIdentity_3 g a), Eqv.aevalEqU submoduleInProof_64.eqv (submoduleZModFinrankIdentity_3 g a)⟩]
  have hinsImpl := spanIdentity_4 hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    hExpBound_11 ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at hinsImpl
  have hL : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d)
      (boxSum ((Finset.range d).erase i) fun i' => entropyFiltration W (evenForm (column g i'))) :=
    IsFixedByStabilizer.renamingZIdentity (SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed _).1 fun i' hi' => adicAbvInProof i' (Finset.mem_of_mem_erase hi') _
      (Eqv.aevalEqU submoduleInProof_64.eqv (submoduleZModFinrankIdentity_3 g i'))) (dependsOnSubmoduleSize _)
  rw [spanIdentity_99 hg hi,
    elimSubmoduleSizeEq (IsFixedByStabilizer.renamingZIdentity (adicAbvInProof i (Finset.mem_range.2 hi) _ (hfi i).fix) (dependsOnSubmoduleSize _)) hL,
    spanIdentity_93 h hG hg,
    (matrixConditionEqMatrix_2 (Z := fun i' => evenForm (column g i')) (linearIndependentZMod g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (boxSum ((Finset.range d).erase i) fun i' => entropyFiltration W (evenForm (column g i'))) =
        boxSum ((Finset.range d).erase i) u from
      spanIdentity fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = lowDigitExtension G (evenForm (column g i)) by simp [u], ← hinsImpl]
    exact spanIdentity fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, RadialMetricAction.boxMidIdentityEq _ (0 : W.M.F), RadialMetricAction.xIdentity,
        IsGoodRule.indIndepEq h hG (submoduleZModFinrankIdentity_3 g i')]
  · dsimp only [c']; split_ifs
    exacts [matrixConditionSubmodule (hfi i').topInProof_2 (hfi i').fix, topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i')]

theorem submoduleZModEqMatrix (g : stableGLModPow p j) (i : ℕ) :
    L2Filtration.IsOpposite (offWindowHighDigits D η l j (evenForm (column g i))) (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) ∧
    ∀ᶠ d in atTop, ∀ BsImpl ≤ coordSubspace p d, conePairing (subspaceFiltration G BsImpl d) (offWindowHighDigits D η l j (evenForm (column g i))) = 0 ∧
      conePairing (subspaceFiltration G BsImpl d) (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = 0 := by
  have hfnImpl := topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i)
  have hopImpl := (aevalIdentity_5 ⟨hfnImpl.matrixCondition_13, hfnImpl.fix'.on (submoduleZModFinrankIdentity_2 g i).ge⟩ ⟨hfnImpl.topInProof_2, hfnImpl.fix.on (submoduleZModFinrankIdentity_2 g i).ge⟩
      (by rw [RadialMetricAction.boxMidIdentityEq, IsGoodRule.indIndepEq h hG (submoduleZModFinrankIdentity_3 g i), (submoduleZModFinrankIdentity_2 g i).top])).1
  refine ⟨hopImpl, ?_⟩
  filter_upwards [stableGL.atTopSubgroup g, eventually_gt_atTop i] with d hg hi BsImpl hB
  have hz := matrixNonneg_2 h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ conePairing (subspaceFiltration G BsImpl d) (offWindowHighDigits D η l j (evenForm (column g i'))) :=
    fun i' _ => hz.2.2 _ ((detMemS h hG (submoduleZModFinrankIdentity_3 g i')).2.impMono (submoduleZModFinrankIdentity_2 g i').detLog)
  have hsum := matrixBound_2 (subspaceFiltration G BsImpl d) (Finset.range d) fun i' => offWindowHighDigits D η l j (evenForm (column g i'))
  have h2 := RadialMetricAction.matrixBound (subspaceFiltration G BsImpl d) (Vf G d)
    (boxSum (Finset.range d) fun i' => offWindowHighDigits D η l j (evenForm (column g i')))
  rw [spanEqSubmoduleSize h hG hg, matrixIdentity_212 h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := RadialMetricAction.matrixBound (subspaceFiltration G BsImpl d) (offWindowHighDigits D η l j (evenForm (column g i)))
      (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from hopImpl, RadialMetricAction.matrixEqZero] at h3; linarith
  · obtain ⟨c, hc, e⟩ := submoduleMatrixEqRangeImage h hG hg hi
    have hVc : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) (Vf G d ⊞₂ c) :=
      (submoduleMatrixIsClosed _).1.box _ (matrixNonneg_2 h hG le_rfl).2.1 _ hc
    have hp := submoduleSize_6 (W := W) (rangeImageOnePoint h hG hB); unfold RadialMetricAction.IdealIndRenameBindData at hp
    rw [e, RadialMetricAction.IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (submoduleSize_6 (IsFixedByStabilizer.renamingZIdentity hVc (dependsOnSubmoduleSize _)))
      (submoduleSize_6 (rangeImageOnePoint h hG hB))]
    linarith [RadialMetricAction.matrixBound (subspaceFiltration G BsImpl d) (Vf G d) c, hz.2.2 c ⟨_, hc⟩, matrixIdentity_212 h hG hB]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
