module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem valueNonneg_63 (p : valuationSubringInProof L) : 0 ≤ h.logCard p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem distDistComm (p : valuationSubringInProof L) (u u' : h.W.M.F) {n : (h.surjectiveIffValuation p).T.toLatticeSystem.X} (hn : (h.surjectiveIffValuation p).integralIdentity n = 0) :
    |(h.surjectiveIffValuation p).b u n - (h.surjectiveIffValuation p).b u' n| ≤ dist u u' * dist n L2Point.o := by
  have key := ((h.surjectiveIffValuation p).integralIdentityIdentity u u').2.2.2.2 n L2Point.o hn (h.surjectiveIffValuation p).integralIdentityEqZero
  simp only [(h.surjectiveIffValuation p).valueEqZero_16, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 (h.surjectiveIffValuation p).totalRank_eq_one u u') dist_nonneg)

theorem distUnfold (ν : h.CharZeroInjectiveCondition) (u u' : h.W.M.F) :
    |boundedDegreeMembership ν u - boundedDegreeMembership ν u'| ≤ dist u u' * h.suppLog_2 ν := by
  unfold boundedDegreeMembership SubmoduleMaskElimMaskData.suppLog_2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := valueNonneg_63 h p
  calc |h.logCard p * (h.surjectiveIffValuation p).b u (ν.n p) - h.logCard p * (h.surjectiveIffValuation p).b u' (ν.n p)|
      = h.logCard p * |(h.surjectiveIffValuation p).b u (ν.n p) - (h.surjectiveIffValuation p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logCard p * (dist u u' * dist (ν.n p) L2Point.o) :=
        mul_le_mul_of_nonneg_left (distDistComm h p u u' (ν.integralIdentity p)) hw
    _ = dist u u' * (h.logCard p * dist (ν.n p) L2Point.o) := by ring

theorem valueNonneg_25 (ν : h.CharZeroInjectiveCondition) : 0 ≤ h.suppLog_2 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (valueNonneg_63 h p) dist_nonneg

theorem valueNonneg_141 {Γ Δ : Type} {W₀ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hW : Loc W₀) (hZImpl : Loc Z)
    (conjInProof_6 : Indep W₀ Z) {S t : h.W.M.F} (hS : IsPolarToInvariants S) (hSLeZ : IsFixedByStabilizer Z S) (ht : IsPolarToInvariants t) (htWImpl : IsFixedByStabilizer W₀ t)
    (htP : QuantitativeCondition h t) (p : valuationSubringInProof L) : 0 ≤ (h.surjectiveIffValuation p).b S ((h.surjectiveIffValuation p).isUnitIffEval t) := by
  haveI := h.isDense
  have h0 : conePairing t S = 0 := ResidueGeometry.matrixEqZero_3 conjInProof_6 ht htWImpl hSLeZ
  have hc : conePairing S.shiftByNegFirstMoment t.shiftByNegFirstMoment = 0 := by
    rw [L2Filtration.matrixIdentity_23 (h.surjectiveIffValuation p).totalRank_eq_one, ResidueGeometry.IsPolarToInvariants.eNNRealLeBall hS, matrixIdentity, h0]; ring
  exact hc ▸ ((h.surjectiveIffValuation p).matrixEqDist S t).1

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
