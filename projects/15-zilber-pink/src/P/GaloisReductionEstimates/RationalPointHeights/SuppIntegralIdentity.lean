module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def suppIntegralIdentity_2 (ν : h.CharZeroInjectiveCondition) (t : valuationSubringInProof L → h.W.M.F) (γ : mixedRenamingGroup) : h.CharZeroInjectiveCondition where
  supp := ν.supp
  n p := (h.surjectiveIffValuation p).isUnitIffEval (γ • t p)
  integralIdentity p := ((h.surjectiveIffValuation p).integralIdentityIdentity (γ • t p) (γ • t p)).2.1

theorem moveSubgroupZModEq (p : valuationSubringInProof L) (γ : mixedRenamingGroup) (u t : h.W.M.F) :
    (h.surjectiveIffValuation p).b (γ • u) ((h.surjectiveIffValuation p).isUnitIffEval (γ • t)) = (h.surjectiveIffValuation p).b u ((h.surjectiveIffValuation p).isUnitIffEval t) := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, h.artinLSeriesEq p γ t, h.sumCongrEq p γ u]

theorem suppLogIdentity_3 (ν : h.CharZeroInjectiveCondition) (t : valuationSubringInProof L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (t p))
    (γ : mixedRenamingGroup) {y : h.W.M.F} (hy : h.RangeStepCondition y) : h.suppLog (suppIntegralIdentity_2 h ν t γ) (γ • y) = h.suppLog ν y := by
  have hH : h.heightImpl (γ • y) = h.heightImpl y := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact h.heightIdentity_2 γ hy
  have hs : ∑ p ∈ (suppIntegralIdentity_2 h ν t γ).supp, h.logCard p * (h.surjectiveIffValuation p).b (γ • y) ((suppIntegralIdentity_2 h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (suppIntegralIdentity_2 h ν t γ).n p = (h.surjectiveIffValuation p).isUnitIffEval (γ • t p) from rfl, ht p hp, moveSubgroupZModEq h p γ y (t p)]
  rw [SubmoduleMaskElimMaskData.suppLog, SubmoduleMaskElimMaskData.suppLog, hH, hs]

theorem sumCongrDistEq (ν : h.CharZeroInjectiveCondition) (t : valuationSubringInProof L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (t p))
    (γ : mixedRenamingGroup) : h.suppLog_2 (suppIntegralIdentity_2 h ν t γ) = h.suppLog_2 ν := by
  rw [SubmoduleMaskElimMaskData.suppLog_2, SubmoduleMaskElimMaskData.suppLog_2]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.aevalEqValuationSubring p).shiftBoundSubtype γ ((h.surjectiveIffValuation p).isUnitIffEval (t p))) L2Point.o = dist ((h.surjectiveIffValuation p).isUnitIffEval (t p)) L2Point.o := by
    conv_lhs => rw [← (h.aevalEqValuationSubring p).baseIdentityMulActionEq γ]
    exact ((h.aevalEqValuationSubring p).isometryInProof_3 γ).dist_eq _ _
  rw [show (suppIntegralIdentity_2 h ν t γ).n p = (h.surjectiveIffValuation p).isUnitIffEval (γ • t p) from rfl, ht p hp, GaussianGeometry.arithmeticActionLeftMulMatrix,
    h.artinLSeriesEq p γ (t p)]
  exact congrArg (fun r => h.logCard p * r) e

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
