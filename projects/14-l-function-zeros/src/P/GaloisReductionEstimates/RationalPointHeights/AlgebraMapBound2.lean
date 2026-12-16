module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.GaloisReductionEstimates.RationalPointHeights.MonoSubsetUnionLeft

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt}

namespace LinkMapBotTheory

theorem monoLeftSubsetUnionLeft {I : Finset MixedAlphabetIndex} {y z : h.W.M.F} (hy : RenamingDisjointCondition I y) (hz : RenamingDisjointCondition I z) :
    RenamingDisjointCondition I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e e' ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e, e']

theorem htNe (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) : StepLogCondition (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct, h1 a]
  · rw [GaussianGeometry.stepEqAct, h2, map_top]
  · rw [GaussianGeometry.stepEqAct, h3 a ha, map_bot]

theorem natAbsInProof_4 (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} (hy : h.RangeStepCondition y) : h.RangeStepCondition (g • y) := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact Ext.isRatInProof_3 h.toExt g hy

end LinkMapBotTheory

theorem algebraMapBound_9 {S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p} (ν : ToExtValuationSubringSuppToExtData S) {algebraMapInProof : ℝ} (hB : h.LogPrimesLogCondition algebraMapInProof) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (algebraMapInProof_163 : δ ≤ R) (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) (toExtInProof_19 : StepLogCondition y δ R)
    (hzMImpl : StepLogCondition z δ R) : ν.DsImpl (y ⊞₂ z) ≤ ν.DsImpl y + ν.DsImpl z + algebraMapInProof * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.RangeStepCondition.monoSubsetUnionLeft hy
  obtain ⟨J, hJImpl⟩ := Ext.RangeStepCondition.monoSubsetUnionLeft hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : RenamingDisjointCondition (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : RenamingDisjointCondition (I ∪ J) z := hJImpl.mono Finset.subset_union_right
  choose n hn0Impl hnb using fun p => (S p).link (ν.n p) (ν.integralIdentity p)
  let τ : h.CharZeroInjectiveCondition := ⟨ν.supp, n, hn0Impl⟩
  have key : ∀ w : h.W.M.F, h.RangeStepCondition w → RenamingDisjointCondition (I ∪ J) w → h.suppLog τ (g • w) = ν.DsImpl w := by
    intro w hw hwI
    have hh : h.heightImpl (g • w) = h.heightImpl w := by
      rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact Ext.heightIdentity_2 h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.suppLog ToExtValuationSubringSuppToExtData.DsImpl
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.logCard p * (h.surjectiveIffValuation p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.logCard p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ algebraMapInProof_163 (LinkMapBotTheory.natAbsInProof_4 g hy) (LinkMapBotTheory.natAbsInProof_4 g hz)
    (LinkMapBotTheory.htNe g toExtInProof_19) (LinkMapBotTheory.htNe g hzMImpl) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have prodMulDistribHprod : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2]
  rw [prodMulDistribHprod, key _ (Ext.piFiniteIccLe h.toExt hy hz) (LinkMapBotTheory.monoLeftSubsetUnionLeft hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end ArtinLSeries.LamDenseIsDenseLamData
