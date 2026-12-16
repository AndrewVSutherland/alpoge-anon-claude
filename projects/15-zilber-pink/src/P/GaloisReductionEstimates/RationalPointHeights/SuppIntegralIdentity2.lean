module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

open Classical in
def suppIntegralIdentity (Ps : Finset (valuationSubringInProof L)) (x : valuationSubringInProof L → h.W.M.F) : h.CharZeroInjectiveCondition where
  supp := Ps
  n := fun p => (h.surjectiveIffValuation p).isUnitIffEval (if p ∈ Ps then x p else 0)
  integralIdentity := fun p => ((h.surjectiveIffValuation p).integralIdentityIdentity _ 0).2.1

theorem suppEqPs (Ps : Finset (valuationSubringInProof L)) (x : valuationSubringInProof L → h.W.M.F) : (suppIntegralIdentity Ps x).supp = Ps := rfl

theorem quantitativeEq {Ps : Finset (valuationSubringInProof L)} (x : valuationSubringInProof L → h.W.M.F) {p : valuationSubringInProof L} (hp : p ∈ Ps) :
    (suppIntegralIdentity Ps x).n p = (h.surjectiveIffValuation p).isUnitIffEval (x p) := by
  simp [suppIntegralIdentity, hp]

theorem logBound_64 {Ps : Finset (valuationSubringInProof L)} (x : valuationSubringInProof L → h.W.M.F) (M : valuationSubringInProof L → ℝ)
    (hM : ∀ p ∈ Ps, radius (x p).shiftByNegFirstMoment ≤ M p) : h.suppLog_2 (suppIntegralIdentity Ps x) ≤ ∑ p ∈ Ps, h.logCard p * M p := by
  unfold SubmoduleMaskElimMaskData.suppLog_2
  rw [suppEqPs]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [quantitativeEq x hp, (h.surjectiveIffValuation p).distIdentity_5]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end ZeroFreeHalfPlane.Field.QuantitativeImpl
