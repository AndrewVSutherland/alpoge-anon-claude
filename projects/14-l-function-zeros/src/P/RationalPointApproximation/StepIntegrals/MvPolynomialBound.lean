module

public import P.RationalPointApproximation.StepIntegrals.RelationGt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricSpaceStepConditionConcaveOn

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

theorem mvPolynomialBound_17 {n : X} (hn : n ∈ S.BsImpl) {y z : L2Filtration 𝔏} (hy : CardFilterCondition y) (hz : CardFilterCondition z)
    (hzb : StepConditionCondition z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.mvPolynomialInProof_4 n y m + S.mvPolynomialInProof_4 n z m - dist n m ^ 2 / (2 * t) - S.polynomialMvPolynomial_2 n y (t • z) ≤
      S.mvPolynomialInProof_4 n (y ⊞₂ z) m := by
  have normAddLe : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : CardFilterCondition (y ⊞₂ z) := by
    unfold CardFilterCondition at *
    rw [L2Filtration.addIdentity, hy, hz, add_zero]
  have htzImpl : CardFilterCondition (t • z) := unfoldMulIdentity hz t
  have hZModDistinct : n ∈ S.Z := S.hZInclusion hn
  have realInProof_45 : S.R n (t • z) ∈ S.Z := S.hZMembership n hn _ htzImpl
  have h2 := S.hMatrixBound_7 n hn (y ⊞₂ z) (t • z) hs htzImpl
  rw [RadialMetricAction.matrixIdentity_2] at h2
  have h3 := S.cmp n hn m hm (t • z) htzImpl
  rw [S.natAbsEqMul m hm t z hz, S.natAbsEqMul n hZModDistinct t z hz, RadialMetricAction.valuationIdentity_3, dist_comm m n] at h3
  have h4 := S.subLeDist_3 m hm (S.R n (t • z)) realInProof_45 y (y ⊞₂ z) hy hs
  rw [RadialMetricAction.distIdentity_4] at h4
  have h4Impl := le_trans (le_abs_self _) h4
  have h6Impl : conePairing (y ⊞₂ z) z = radius z ^ 2 + conePairing y z := by
    have e1 := RadialMetricAction.integrableOnEqIoi z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = radius y := by
      rw [RadialMetricAction.boxMidIdentityEq]
      exact RadialMetricAction.distIdentity_4 z y
    have e3Impl := RadialMetricAction.powEqMatrix y z
    rw [e2] at e1
    rw [RadialMetricAction.matrixIdentity (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have phiInProof_4 : radius z * D ≤ D ^ 2 / (2 * t) + t * radius z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * radius z ^ 2 / 2 - radius z * D = (D - t * radius z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * radius z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * radius z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * radius z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * radius z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * radius z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hValuationEqBy_14 : (t : ℝ) * conePairing (y ⊞₂ z) z = t * radius z ^ 2 + t * conePairing y z := by
    rw [h6Impl]
    ring
  unfold mvPolynomialInProof_4 polynomialMvPolynomial_2 mvPolynomialInProof_4
  rw [RadialMetricAction.matrixIdentity_2]
  linarith

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation
