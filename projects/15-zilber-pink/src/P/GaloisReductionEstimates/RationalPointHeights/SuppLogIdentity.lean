module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem cardNeOne {Γ Δ : Type} {W₀ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} {I₀ J₀ : Finset MixedAlphabetIndex}
    (dependsOnInProof_14 : DependsOn W₀ (I₀ : Set MixedAlphabetIndex)) (dependsOnInProof_16 : DependsOn Z (J₀ : Set MixedAlphabetIndex)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : SubmoduleMatrixSubmoduleSize_2 y) (hf : SubmoduleMatrixSubmoduleSize_2 f) (hS : SubmoduleMatrixSubmoduleSize_2 S) :
    ∃ (g g' : mixedRenamingGroup) (I J : Finset MixedAlphabetIndex), Disjoint I J ∧ moveVar g W₀ = W₀ ∧ moveVar g' Z = Z ∧
      RenamingDisjointCondition I (g • y) ∧ RenamingDisjointCondition I (g • f) ∧ RenamingDisjointCondition J (g' • S) := by
  classical
  obtain ⟨MvPolynomialSubgroupCondition_13, hIsIntegralIdentity_5⟩ := hy
  obtain ⟨FractionRingMvPolynomialCarrier, hKf⟩ := hf
  obtain ⟨artinLSeries, derivationInProof_134⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := existsDisjoint ((MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := existsDisjoint (artinLSeries \ J₀) (J₀ ∪ ((MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) ∩ I₀ ∪ I₁))
  have hK : (MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) ∩ I₀ ∪ (MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) \ I₀ = MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hLeOfMulLeMulLeftIdentity : artinLSeries ∩ J₀ ∪ artinLSeries \ J₀ = artinLSeries := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) ∩ I₀) ((MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (artinLSeries ∩ J₀) (artinLSeries \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (MvPolynomialSubgroupCondition_13 ∪ FractionRingMvPolynomialCarrier) ∩ I₀ ∪ I₁, artinLSeries ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine ResidueGeometry.Renaming.zIdentity_2 hg.renaming.1 ?_ dependsOnInProof_14
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine ResidueGeometry.Renaming.zIdentity_2 hg'.renaming.1 ?_ dependsOnInProof_16
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (hIsIntegralIdentity_5.mono (by rw [hK]; exact Finset.subset_union_left)).elimNeZero hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).elimNeZero hg hd
  · exact (derivationInProof_134.mono hLeOfMulLeMulLeftIdentity.symm.le).elimNeZero hg' hd'

theorem isRatInProof_8 {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : mixedRenamingGroup) : h.IsRat (g • y) R B := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact hy.valuationStrictBound g

theorem suppLogIdentity_4 (ν : h.CharZeroInjectiveCondition) (t : valuationSubringInProof L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (t p))
    (g : mixedRenamingGroup) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.RangeStepCondition y) :
    h.suppLog ν (g • y) = h.suppLog ν y := by
  have hs : ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.surjectiveIffValuation p).isUnitIffEval (t p)) = (h.surjectiveIffValuation p).isUnitIffEval (t p) := by
      rw [← SubmoduleMaskElimMaskData.artinLSeriesEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hg p hp]
    have hb : (h.surjectiveIffValuation p).b (g • y) (ν.n p) = (h.surjectiveIffValuation p).b y (ν.n p) := by
      rw [ht p hp, GaussianGeometry.arithmeticActionLeftMulMatrix]
      conv_lhs => rw [← key]
      exact SubmoduleMaskElimMaskData.sumCongrEq h p g y _
    rw [hb]
  have hh : h.heightImpl (g • y) = h.heightImpl y := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact h.toExt.heightIdentity_2 g hy
  unfold SubmoduleMaskElimMaskData.suppLog
  rw [hh, hs]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
