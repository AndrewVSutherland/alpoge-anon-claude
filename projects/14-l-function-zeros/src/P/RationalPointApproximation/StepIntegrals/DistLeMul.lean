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

theorem distLeMul_43 {n : X} (hn : n ∈ S.BsImpl) {y z : L2Filtration 𝔏} (hy : CardFilterCondition y) (hz : CardFilterCondition z)
    (hzb : StepConditionCondition z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.polynomialMvPolynomial_2 n y z := by
  set s := y ⊞₂ z with hs_defImpl
  have hscImpl : CardFilterCondition s := by
    have h1 := RadialMetricAction.matrixBound (L2Filtration.const (1 : ℝ) : L2Filtration 𝔏) y z
    have h2 := RadialMetricAction.matrixBound (L2Filtration.const (-1 : ℝ) : L2Filtration 𝔏) y z
    simp only [L2Filtration.matrixEqMul] at h1 h2
    unfold CardFilterCondition at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.BsImpl := S.stepCondition_10 n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.hZMembership n hn s hscImpl
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have hCardLeR := S.hDistBound_6 n hn s z hscImpl hz
  have heightLeFinrank : dist s z = radius y := by
    rw [hs_defImpl, RadialMetricAction.boxMidIdentityEq, dist_comm]
    exact RadialMetricAction.distIdentity_4 z y
  have hysImpl : dist y s = radius z := by
    rw [hs_defImpl]
    exact RadialMetricAction.distIdentity_4 y z
  have finiteIndexInProof_16 := S.hMatrixBound_7 n hn y s hy hscImpl
  have hsq := RadialMetricAction.integrableOnEqIoi y s
  have hnb : radius s ^ 2 = radius y ^ 2 + radius z ^ 2 + 2 * conePairing y z := RadialMetricAction.powEqMatrix y z
  have hDistEqBy_2 : dist (S.R n s) (S.R n z) ^ 2 ≤ radius y ^ 2 := by
    rw [← heightLeFinrank]
    gcongr
  rw [hysImpl] at hsq
  unfold polynomialMvPolynomial_2 mvPolynomialInProof_4
  linarith

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation
