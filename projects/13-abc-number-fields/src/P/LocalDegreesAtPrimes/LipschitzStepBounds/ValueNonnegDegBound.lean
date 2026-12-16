import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

theorem valueNonneg_120 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.IsStepGenerated S)
    (hT : A.IsStepGenerated T) : 0 ≤ boundConditionPrimesLog A q S T := by
  have h : Real.log q * A.localJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S T := by
    have h' := (AddNeTopToRealLeAddTheory.summableGtLog_3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundConditionPrimesLog BoundCondition.primesLog_3
  linarith

theorem valueNonnegDegBound : ArithmeticActionSpanBoundCondition := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegImpl := d.degBoundInProof hS hT
  have hb := ArithmeticGaussianGeometry.addBound_86 q d hS hT n
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb differentiableOnEqExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegImpl
  unfold polynomialInProof_2 boundConditionPrimesLog BoundCondition.primesLog_3
  linarith [hb', hdegImpl]

end Arithmetic.E.ValuationSubringMvPolynomial
