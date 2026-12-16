module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.RationalPointApproximation.StepIntegrals.MatrixBound3

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction

theorem matrixBound_21 {A : ArithmeticGaussianGeometry} (h : PrimesRangeCondition A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).isUnitIffEval (s • z)) ≤
      s * conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment := by
  set v := A.pl P with hvImpl
  have hm : totalRank (A.M.Sub Unit) = 1 := v.totalRank_eq_one
  have hy0 : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * radius y.shiftByNegFirstMoment + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp L2Filtration.denseRangeInProof z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have hd0Impl : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := matrixBound_77 h P y z₀ hfin s
  have hnuImpl : dist (v.isUnitIffEval (s • z)) (v.isUnitIffEval (s • z₀)) ≤ s * dist z z₀ :=
    ((v.integralIdentityIdentity _ _).1).trans ((L2Filtration.distBound_2 hm _ _).trans (le_of_eq (RadialMetricAction.dist_smul_eq_mul s z z₀)))
  have h1 := distBound_117 v y (v.integralIdentityIdentity (s • z) (s • z)).2.1 (v.integralIdentityIdentity (s • z₀) (s • z₀)).2.1
  have h1Impl : v.b y (v.isUnitIffEval (s • z)) ≤ v.b y (v.isUnitIffEval (s • z₀)) + radius y.shiftByNegFirstMoment * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left hnuImpl hy0]
  have h3 := matrixLeDist (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z₀).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment
  have hdr : dist (A.reduceFiltration P z₀).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment ≤ dist z z₀ := by
    rw [resIdentity_29, resIdentity_29]
    have h4 := (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul z₀.shiftByNegFirstMoment z.shiftByNegFirstMoment
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((L2Filtration.distBound_2 hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : radius (A.reduceFiltration P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
    rw [resIdentity_29, ArithmeticGaussianGeometry.resIdentity_3]
  rw [hnr] at h3
  have h5 : conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z₀).shiftByNegFirstMoment ≤ conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment + radius y.shiftByNegFirstMoment * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have h6Impl : (s : ℝ) * conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z₀).shiftByNegFirstMoment ≤
      s * conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment + s * (radius y.shiftByNegFirstMoment * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * radius y.shiftByNegFirstMoment * dist z z₀ ≤ ε := by
    have h8Impl : 2 * s * radius y.shiftByNegFirstMoment * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hd0Impl
    have h9Impl : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h1Impl, h6Impl, h7]

end ZeroFreeHalfPlane
