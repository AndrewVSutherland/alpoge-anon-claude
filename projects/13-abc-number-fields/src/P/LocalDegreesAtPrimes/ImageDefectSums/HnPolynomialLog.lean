import P.LocalDegreesAtPrimes.ImageDefectSums.SubStepCondition
import P.LocalDegreesAtPrimes.ImageDefectSums.LogPolynomial

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework RadialMetricAction Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralIdentityCondition_5

theorem boundedDegreeMvPolynomial_7 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) : (A.natDegreeNeEval_2 q).b 0 n = 0 := by
  have h := (A.natDegreeNeEval_2 q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2Filtration.natAbsEqX, RadialMetricAction.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem polynomialLog_2 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.polynomialInProof_2 q n T - A.polynomialInProof_2 q n' T| ≤ Real.log q * dist n n' := by
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.distCardUnit (T := (A.natDegreeNeEval_2 q).T) (A.B.hGrpOverIdentity q T).1 n n'
  rw [SubmoduleMaskElimMaskData.polynomialInProof_2, SubmoduleMaskElimMaskData.polynomialInProof_2, show A.asIdealEqP T + Real.log q * A.B.grpOverPrimes q T
      n - (A.asIdealEqP T + Real.log q * A.B.grpOverPrimes q T n') =
      Real.log q * (A.B.grpOverPrimes q T n - A.B.grpOverPrimes q T n') by ring, abs_mul, abs_of_nonneg differentiableOnEqExp]
  exact mul_le_mul_of_nonneg_left h differentiableOnEqExp

theorem logDist (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n n' : A.X q) (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0)
    (hn' : (A.natDegreeNeEval_2 q).integralIdentity n' = 0) (y : A.M.F) :
    |A.logInProof_2 q n y - A.logInProof_2 q n' y| ≤ Real.log q * (radius y.shiftByNegFirstMoment * dist n n') := by
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.natDegreeNeEval_2 q).integralIdentityIdentity y 0).2.2.2.2 n n' hn hn'
  rw [boundedDegreeMvPolynomial_7, boundedDegreeMvPolynomial_7, sub_zero, sub_zero, L2Filtration.valueEqZero_42] at h
  rw [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.logInProof_2, show A.D y - Real.log q *
      (A.natDegreeNeEval_2 q).b y n - (A.D y - Real.log q * (A.natDegreeNeEval_2 q).b y n') =
      -(Real.log q * ((A.natDegreeNeEval_2 q).b y n - (A.natDegreeNeEval_2 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg differentiableOnEqExp]
  exact mul_le_mul_of_nonneg_left h differentiableOnEqExp

theorem distSubZero_2 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.grpOverPrimes q S n - A.B.grpOverPrimes q T n| ≤ √(RealValuedLattice.rankDistance S T) * dist n L2Point.o := by
  have h := ((A.natDegreeNeEval_2 q).integralIdentityIdentity (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T)).2.2.2.2 n L2Point.o hn (A.natDegreeNeEval_2 q).integralIdentityEqZero
  rw [(A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).valueEqZero_16, sub_zero, sub_zero, PrimesSubCondition_6.rangeStepGrpOverEq A q n S hn,
    PrimesSubCondition_6.rangeStepGrpOverEq A q n T hn] at h
  have hc : dist (L2Filtration.ofLatticeElement S).shiftByNegFirstMoment (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ √(RealValuedLattice.rankDistance S T) := by
    refine (L2Filtration.distBound_2 (A.natDegreeNeEval_2 q).totalRank_eq_one _ _).trans_eq ?_
    rw [← L2Filtration.distIdentity_19, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end PrimesIntegralIdentityCondition_5

theorem hnPolynomialLog : PrimesIntegralIdentityCondition_5 := fun A q n n' hn hn' =>
  ⟨PrimesIntegralIdentityCondition_5.polynomialLog_2 A q n n', PrimesIntegralIdentityCondition_5.logDist A q n n' hn hn',
      PrimesIntegralIdentityCondition_5.distSubZero_2 A q n hn⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
