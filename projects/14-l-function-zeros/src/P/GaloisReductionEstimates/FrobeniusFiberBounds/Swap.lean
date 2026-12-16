module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.SubmonoidEndLeMatrix

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : MonotoneCharZeroCondition p M}
    (ihInProof_2 : L2Filtration.IsOpposite z₀ n') (hk : L2Filtration.PairingsCancelOnSteps z₀ n' y)
    (hSphereMembership : ε * radius y ^ 2 - g ≤ submonoidEnd.isIntegralToSubring s (z₀ ⊞₂ ε • y) ζ - submonoidEnd.isIntegralToSubring s z₀ ζ)
    (hζ : radius ζ ^ 2 ≤ radius y ^ 2 + o₁) (hω : ω.MatrixSubmonoidEndCondition) (hβ : β ≤ submonoidEnd.isIntegralToSubring s z₀ ω - ω.ringHomEqSupport)
    (hSLeUniv : dist (ω.ringHomBound w) y' ≤ o₂) (hβ' : -β' ≤ conePairing y' n') :
    ε * conePairing ζ ω ≤ ε * conePairing y' y + β' - β + o₂ * (radius z₀ + ε * radius y) +
      radius ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at hSphereMembership
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * radius y := by rw [hz₁, distIdentity_4, valuationIdentity_3]
  have logInProof_154 := submonoidEnd.matrixLeSub (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [submonoidEnd.mulIdentity_37, submonoidEnd.mulIdentity_37, valuationIdentity_3, matrixIdentity_4, hdist] at logInProof_154
  have hsq : (ε * radius y) ^ 2 + (ε * radius ζ) ^ 2 - 2 * (ε * submonoidEnd.isIntegralToSubring s z₁ ζ - ε * submonoidEnd.isIntegralToSubring s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hSphereMembership hε
    nlinarith
  have oneLeExpExp := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (valueNonneg ω)
  have elimNode := submonoidEndLeMatrix_2 p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans hSLeUniv
  have hfy : conePairing (ω.ringHomBound w) z₁ - conePairing y' z₁ ≤ radius z₁ * o₂ := by
    have h := matrixLeDist z₁ (ω.ringHomBound w) y'
    rw [matrixIdentity z₁, matrixIdentity z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hSLeUniv (valueNonneg _))
  have hnz : radius z₁ ≤ radius z₀ + ε * radius y := by
    have hs := powEqMatrix z₀ (ε • y)
    have hcs := (abs_le.mp (matrixLeMul z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [valuationIdentity_3] at hs hcs
    nlinarith [valueNonneg z₀, valueNonneg y, valueNonneg z₁, mul_nonneg hε (valueNonneg y)]
  have hfo : radius z₁ * o₂ ≤ o₂ * (radius z₀ + ε * radius y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have hidImpl : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, boxMidIdentityEq z₀, L2Filtration.IsOpposite.xIdentity_4 ihInProof_2 (L2Filtration.IsOpposite.smulStep ihInProof_2 hk ε)]
  have prodMulDistribHprod := matrixBound y' z₁ n'
  rw [hidImpl, matrixIdentity_2] at prodMulDistribHprod
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * radius ω = radius ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
