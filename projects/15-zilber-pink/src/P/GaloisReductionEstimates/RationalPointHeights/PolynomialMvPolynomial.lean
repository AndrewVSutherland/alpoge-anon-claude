module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

def polynomialMvPolynomial_2 (u x : L2Filtration 𝔏) : ℝ := v.b u (v.isUnitIffEval x) - conePairing u x

theorem xIdentity_3 {x : L2Filtration 𝔏} (hx : x.firstMoment = 0) : x.shiftByNegFirstMoment = x := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [hx, neg_zero, L2Filtration.natAbsEqX]

theorem valueNonneg_28 {u x : L2Filtration 𝔏} (hu : u.firstMoment = 0) (hx : x.firstMoment = 0) : 0 ≤ polynomialMvPolynomial_2 v u x := by
  have h := (v.matrixEqDist u x).1
  rw [xIdentity_3 hu, xIdentity_3 hx] at h
  unfold polynomialMvPolynomial_2
  linarith

theorem subLeDist_6 {y y' : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hy' : y'.firstMoment = 0) {n : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Point.o := by
  have h := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn v.integralIdentityEqZero
  rw [v.valueEqZero_16, v.valueEqZero_16, sub_zero, sub_zero, xIdentity_3 hy, xIdentity_3 hy'] at h
  exact h

theorem subLeDist_4 {y : L2Filtration 𝔏} (hy : y.firstMoment = 0) {n n' : v.T.toLatticeSystem.X} (hn : v.integralIdentity n = 0)
    (hn' : v.integralIdentity n' = 0) : |v.b y n - v.b y n'| ≤ radius y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.natAbsEqMul (0 : ℝ≥0) 0 y m
    rw [L2Filtration.natAbsEqX] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).firstMoment = 0 := by rw [RadialMetricAction.valueEqZero_3, L2Filtration.valueEqZero_6]
  have h := (v.integralIdentityIdentity y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, xIdentity_3 hy, xIdentity_3 hz, RadialMetricAction.valueEqZero_3] at h
  simpa [RadialMetricAction.radius] using h

theorem distHy {y y' x x' : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hy' : y'.firstMoment = 0) (hx : x.firstMoment = 0)
    (hx' : x'.firstMoment = 0) :
    |v.b y (v.isUnitIffEval x) - v.b y' (v.isUnitIffEval x')| ≤ radius y * dist x x' + dist y y' * radius x' := by
  have hl := v.integralIdentityIdentity x x'
  have h1 := subLeDist_4 v hy (hl.2.1) ((v.integralIdentityIdentity x' x).2.1) (n := v.isUnitIffEval x) (n' := v.isUnitIffEval x')
  have h2 := subLeDist_6 v hy hy' ((v.integralIdentityIdentity x' x).2.1) (n := v.isUnitIffEval x')
  rw [v.distIdentity_5, xIdentity_3 hx'] at h2
  have hd : dist (v.isUnitIffEval x) (v.isUnitIffEval x') ≤ dist x x' := by
    have := hl.1
    rwa [xIdentity_3 hx, xIdentity_3 hx'] at this
  have hy0 := RadialMetricAction.valueNonneg y
  calc |v.b y (v.isUnitIffEval x) - v.b y' (v.isUnitIffEval x')|
      ≤ |v.b y (v.isUnitIffEval x) - v.b y (v.isUnitIffEval x')| + |v.b y (v.isUnitIffEval x') - v.b y' (v.isUnitIffEval x')| := abs_sub_le _ _ _
    _ ≤ radius y * dist (v.isUnitIffEval x) (v.isUnitIffEval x') + dist y y' * radius x' := add_le_add h1 h2
    _ ≤ radius y * dist x x' + dist y y' * radius x' := by gcongr

theorem powIdentity_41 {x : L2Filtration 𝔏} (hx : x.firstMoment = 0) : v.b x (v.isUnitIffEval x) = radius x ^ 2 := by
  have h1 := (v.matrixEqDist x x).1
  have h2 := v.distBound_13 x (v.isUnitIffEval x)
  rw [v.distIdentity_5, xIdentity_3 hx] at h2
  rw [xIdentity_3 hx, RadialMetricAction.matrixEqPow] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem mvPolynomialIffMatrix {x x' : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hx' : x'.firstMoment = 0) :
    dist x x' ^ 2 - 2 * (polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x') ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have hl := (v.integralIdentityIdentity x x').2.2.2.2 (v.isUnitIffEval x) (v.isUnitIffEval x') (v.integralIdentityIdentity x x).2.1
    (v.integralIdentityIdentity x' x').2.1
  rw [xIdentity_3 hx, xIdentity_3 hx', powIdentity_41 v hx, powIdentity_41 v hx'] at hl
  have hD := RadialMetricAction.integrableOnEqIoi x x'
  have hc := RadialMetricAction.matrixIdentity x x'
  have e1 := valueNonneg_28 v hx' hx
  have e2 := valueNonneg_28 v hx hx'
  unfold polynomialMvPolynomial_2 at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have hn0Impl := dist_nonneg (x := v.isUnitIffEval x) (y := v.isUnitIffEval x')
  have hd0Impl := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.isUnitIffEval x) (v.isUnitIffEval x'))]

end ZeroFreeHalfPlane
