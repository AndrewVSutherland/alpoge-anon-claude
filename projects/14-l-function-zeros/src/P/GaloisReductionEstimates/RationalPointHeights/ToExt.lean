module

public import P.GaloisReductionEstimates.RationalPointHeights.AlgebraMapBound2
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.MLeNRLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MonoRightToExtTheory

theorem actApp_2 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) :
    StepLogCondition (h.W.actFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct, ← h1 a]
  · rw [GaussianGeometry.stepEqAct, h2]; simp
  · rw [GaussianGeometry.stepEqAct, h3 a ha]; simp

theorem monoLeftSubsetUnionLeft {h : Ext L} {I : Finset MixedAlphabetIndex} {y z : h.W.M.F} (hy : RenamingDisjointCondition I y) (hz : RenamingDisjointCondition I z) :
    RenamingDisjointCondition I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e e' ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e, e']

def toExtInProof_17 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) : ToExtValuationSubringSuppToExtData S :=
  ⟨s, fun _ => L2Point.o, fun p => (S p).surjectiveIffValuation.integralIdentityEqZero⟩

theorem sumCongrAddZeroEq {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L))
    (y : h.W.M.F) : (toExtInProof_17 S s).DsImpl y = HsImpl S s y := by
  simp only [ToExtValuationSubringSuppToExtData.DsImpl, HsImpl, toExtInProof_17]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y L2Point.o = 0 := (S p).surjectiveIffValuation.valueEqZero_16 y
  rw [e, add_zero]

end MonoRightToExtTheory

theorem adjoinIdentity_2 {h : SubmoduleMaskElimMaskData L} {algebraMapInProof : ℝ} (hB : h.LogPrimesLogCondition algebraMapInProof) {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p)
    (s : Finset (valuationSubringInProof L)) {w : h.W.M.F} {I : Finset MixedAlphabetIndex} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.RangeStepCondition w) (hI : RenamingDisjointCondition I w) (hM : StepLogCondition w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset MixedAlphabetIndex), h.RangeStepCondition w' ∧ RenamingDisjointCondition I' w' ∧ StepLogCondition w' δ (2 * r) ∧
      HsImpl S s w' ≤ 2 * HsImpl S s w + algebraMapInProof * r * Real.log (2 * r / δ) ∧
      radius (polynomialIff w') ≤ 2 * radius (polynomialIff w) ∧ radius w' ^ 2 ≤ 2 * radius w ^ 2 + 2 * radius (polynomialIff w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := existsDisjoint I I
  have hud : g • w = h.W.actFiltration g w := GaussianGeometry.arithmeticActionLeftMulMatrix h.W g w
  have huF : h.RangeStepCondition (g • w) := hud ▸ h.toExt.isRatInProof_3 g hw
  have huM : StepLogCondition (g • w) δ r := hud ▸ MonoRightToExtTheory.actApp_2 h.toExt g hM
  have hIntegerIdentity_2 : RenamingDisjointCondition I₂ (g • w) := by
    have e := RenamingDisjointCondition.elimNeZero (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have isIntegralInProof_188 : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : polynomialIff (g • w) = polynomialIff w := (h.toExt.polynomialIffIdentity_3 w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.piFiniteIccLe hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact MonoRightToExtTheory.monoLeftSubsetUnionLeft (hI.mono Finset.subset_union_left) (hIntegerIdentity_2.mono Finset.subset_union_right)
  · rw [two_mul]
    exact StepLogCondition.box hδ hM huM
  · have prodMulDistribHprod := LamDenseIsDenseLamData.algebraMapBound_9 (MonoRightToExtTheory.toExtInProof_17 S s) hB hδ hδr hw huF hM huM
    rw [MonoRightToExtTheory.sumCongrAddZeroEq, MonoRightToExtTheory.sumCongrAddZeroEq, MonoRightToExtTheory.sumCongrAddZeroEq] at prodMulDistribHprod
    have hh : h.heightImpl (g • w) = h.heightImpl w := by rw [hud]; exact h.toExt.heightIdentity_2 g hw
    have hu : HsImpl S s (g • w) = HsImpl S s w := by
      simp only [HsImpl, hh, (S _).unfoldInlEq]
    linarith
  · rw [(h.toExt.polynomialIffIdentity_3 w (g • w) 1 g).2.1, hpu]
    have e := powEqMatrix (polynomialIff w) (polynomialIff w)
    rw [matrixEqPow] at e
    nlinarith [valueNonneg (polynomialIff w ⊞₂ polynomialIff w), valueNonneg (polynomialIff w)]
  · have hprodImpl := h.toExt.infinitePlaceEqZero I I₂ isIntegralInProof_188 w w (g • w) (g • w) hI hI hIntegerIdentity_2 hIntegerIdentity_2
    have hnuImpl : radius (g • w) ^ 2 = radius w ^ 2 := by
      rw [← matrixEqPow, ← matrixEqPow, hud, GaussianGeometry.matrixIdentity_34]
    have hip : conePairing w (g • w) = radius (polynomialIff w) ^ 2 := by rw [hprodImpl.2.1, hpu, matrixEqPow]
    rw [powEqMatrix, hnuImpl, hip]
    linarith

end ArtinLSeries.LamDenseIsDenseLamData.MLeNRLeTheory
