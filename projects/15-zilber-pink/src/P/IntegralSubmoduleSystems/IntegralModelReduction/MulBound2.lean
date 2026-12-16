module

public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
import P.GaloisReductionEstimates.PrimeDigitCones.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem addBound_324 {y x x' : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hx : x.firstMoment = 0) (hx' : x'.firstMoment = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.isUnitIffEval x) + t * v.b y (v.isUnitIffEval x') - radius y * √((polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x') / 2) ≤
      v.b y (v.isUnitIffEval (geodesicPoint x x' t)) := by
  have hvol : ∀ z : L2Filtration 𝔏, v.integralIdentity (v.isUnitIffEval z) = 0 := fun z => (v.integralIdentityIdentity z z).2.1
  have hmem : ∀ z : L2Filtration 𝔏, v.isUnitIffEval z ∈ {n ∈ v.B | v.integralIdentity n = 0} := fun z => ⟨v.integralIdentityMem z, hvol z⟩
  have hp0 : v.integralIdentity (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval x') t) = 0 :=
    (v.integralIdentityIdentity_5.convex _ (hmem x) _ (hmem x') t ht).2
  have hDenIdentity_3 : (1 - t) * v.b y (v.isUnitIffEval x) + t * v.b y (v.isUnitIffEval x') ≤ v.b y (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval x') t) :=
    v.distSubZero y _ _ t ht
  have hlip := subLeDist_4 v hy (hvol (geodesicPoint x x' t)) hp0
  have hgx : dist (v.isUnitIffEval (geodesicPoint x x' t)) (v.isUnitIffEval x) ≤ dist (geodesicPoint x x' t) x := distBound_132 v _ x
  have hgx' : dist (v.isUnitIffEval (geodesicPoint x x' t)) (v.isUnitIffEval x') ≤ dist (geodesicPoint x x' t) x' := distBound_132 v _ x'
  have ht0Impl : 0 ≤ t := ht.1
  have ht1Impl : t ≤ 1 := ht.2
  have h1 : dist x (geodesicPoint x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_geodesicPoint_le x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (geodesicPoint x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_geodesicPoint_le x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have hsq1 : dist (v.isUnitIffEval (geodesicPoint x x' t)) (v.isUnitIffEval x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (geodesicPoint x x' t) x] at h
    linarith
  have hsq2 : dist (v.isUnitIffEval (geodesicPoint x x' t)) (v.isUnitIffEval x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (geodesicPoint x x' t) x'] at h
    linarith
  have hcnImpl := dist_sq_geodesicPoint_le (v.isUnitIffEval x) (v.isUnitIffEval x') (v.isUnitIffEval (geodesicPoint x x' t)) ht
  have edgeInProof_6 := mvPolynomialIffMatrix v hx hx'
  have he := valueNonneg_28 v hx' hx
  have heImpl := valueNonneg_28 v hx hx'
  have httImpl : 0 ≤ t * (1 - t) := mul_nonneg ht0Impl (sub_nonneg.2 ht1Impl)
  have hA : dist (v.isUnitIffEval (geodesicPoint x x' t)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2) := by
    nlinarith [hcnImpl, mul_le_mul_of_nonneg_left hsq1 (sub_nonneg.2 ht1Impl), mul_le_mul_of_nonneg_left hsq2 ht0Impl]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2) ≤
      t * (1 - t) * (2 * (polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) httImpl
  have hC : t * (1 - t) * (2 * (polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x')) ≤ (polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he heImpl) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.isUnitIffEval (geodesicPoint x x' t)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval x') t) ≤
      √((polynomialMvPolynomial_2 v x' x + polynomialMvPolynomial_2 v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ radius y := by unfold RadialMetricAction.radius; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, hDenIdentity_3, h3]

theorem mulBoundInProof_49 {y x : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hx : x.firstMoment = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.isUnitIffEval x) ≤ v.b y (v.isUnitIffEval (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := addBound_324 v hy L2Filtration.valueEqZero_6 hx ht'
  have hExpIdentity_4 : geodesicPoint (0 : L2Filtration 𝔏) x (t : ℝ) = t • x := by
    rw [toNNRealIdentity_2 _ _ ht']
    simp
  have hd1Impl : polynomialMvPolynomial_2 v x 0 = 0 := by
    unfold polynomialMvPolynomial_2
    rw [v.integralIdentityEq, v.valueEqZero_16]
    simp [RadialMetricAction.conePairing, RadialMetricAction.radius]
  have hd2Impl : polynomialMvPolynomial_2 v 0 x = 0 := by
    unfold polynomialMvPolynomial_2
    rw [valueEqZero_226]
    simp [RadialMetricAction.conePairing, RadialMetricAction.radius, dist_comm (0 : L2Filtration 𝔏) x]
  have hHgx : v.b y (v.isUnitIffEval 0) = 0 := by rw [v.integralIdentityEq, v.valueEqZero_16]
  rw [hExpIdentity_4, hd1Impl, hd2Impl, hHgx] at key
  simpa using key

end ZeroFreeHalfPlane
