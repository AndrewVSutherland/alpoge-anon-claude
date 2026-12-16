import P.NumberFieldHouses.IdealNormBounds.FinrankIdeal

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace NumberFieldMvPolynomialRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldMvPolynomialRelInfinite F r)

theorem mulBoundIdentity_5 : (R.M₁ : 𝓞 F) = (R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.notBallCountable := by
  simp only [M₁]; push_cast; ring

theorem mulIdentity_998 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem powEqMul : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have hz : R.ζ ^ r * R.α ^ r = (R.mulBoundInProof : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [mulBoundIdentity_5]; simp only [a₁]
  linear_combination (R.U * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂) * hz -
    ((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable) * singleIdentity

theorem powEqMul_2 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have hx : R.ξ ^ r * R.β ^ r = (R.constantCoeffEqAdd : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [mulBoundIdentity_5]; simp only [b₁]
  linear_combination (R.V * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂) * hx -
    ((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable) * evalIdentity

theorem mulIdentity_70 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  rw [mulBoundIdentity_5]; simp only [c₁]
  linear_combination -((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb) * polynomialEqMvPolynomial

end NumberFieldMvPolynomialRelInfinite

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldMvPolynomialRelInfinite F r)

theorem coeffGtIdentity_13 : totalDegreeMul R LtImpl.coeffGt = R.α := rfl
theorem equivPermIdentity_36 : totalDegreeMul R LtImpl.eighthPowerDifference = R.β := rfl
theorem mulIdentity_1146 : totalDegreeMul R LtImpl.aevalEqCoeff = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem mulIdentity_936 : totalDegreeMul R LtImpl.b0Impl = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem mulIdentity_1178 : totalDegreeMul R LtImpl.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem mulIdentity_1045 : totalDegreeMul R LtImpl.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem mulIdentity_1282 : totalDegreeMul R LtImpl.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem powIdentity_1223 : totalDegreeMul R LtImpl.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem relEq_2 : totalDegreeMul R LtImpl.s = R.t₀ := rfl
theorem addIdentity_681 : totalDegreeMul R LtImpl.t = R.s₀ + R.t₀ := rfl
theorem relEq : totalDegreeMul R LtImpl.maxLeRange = R.φ := rfl
theorem mulIdentity_1466 : totalDegreeMul R (LtImpl.q 0) = R.t' * R.c₁ := rfl
theorem mulIdentity_1540 : totalDegreeMul R (LtImpl.q 1) = R.s' * R.c₁ := rfl
theorem mulIdentity_1380 : totalDegreeMul R (LtImpl.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aevalIdentity_585 : aeval (totalDegreeMul R) (finrankEqSubmodule r 0) = R.U := by
  simp only [finrankEqSubmodule, map_prod, map_pow, aeval_X]; rfl
theorem aevalIdentity_677 : aeval (totalDegreeMul R) (finrankEqSubmodule r 1) = R.V := by
  simp only [finrankEqSubmodule, map_prod, map_pow, aeval_X]; rfl
theorem aevalIdentity_534 : aeval (totalDegreeMul R) (finrankEqSubmodule r 2) = R.W := by
  simp only [finrankEqSubmodule, map_prod, map_pow, aeval_X]; rfl
theorem aevalIdentity_512 : aeval (totalDegreeMul R) (mvPolynomialInProof_4 r) = R.φ := by
  simp only [mvPolynomialInProof_4, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aevalEqZero_135 : aeval (totalDegreeMul R) (rel r 0) = 0 := by
  have e : rel r 0 = X LtImpl.aevalEqCoeff - finrankEqSubmodule r 0 * (finrankEqSubmodule r 2 * X (LtImpl.q 1) + X LtImpl.eighthPowerDifference ^ r * finrankEqSubmodule r 1 * X (LtImpl.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalIdentity_585, aevalIdentity_677, aevalIdentity_534, mulIdentity_1146, mulIdentity_1540,
    mulIdentity_1380, equivPermIdentity_36, NumberFieldMvPolynomialRelInfinite.s', NumberFieldMvPolynomialRelInfinite.t']
  linear_combination (R.U * R.a₁) * R.mulIdentity_998 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.mulBoundInProof_3 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.mulIdentity_70 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.powEqMul_2

theorem aevalEqZero_193 : aeval (totalDegreeMul R) (rel r 1) = 0 := by
  have e : rel r 1 = X LtImpl.b0Impl - finrankEqSubmodule r 1 * (finrankEqSubmodule r 2 * X (LtImpl.q 0) - X LtImpl.coeffGt ^ r * finrankEqSubmodule r 0 * X (LtImpl.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalIdentity_585, aevalIdentity_677, aevalIdentity_534, mulIdentity_936, mulIdentity_1466,
    mulIdentity_1380, coeffGtIdentity_13, NumberFieldMvPolynomialRelInfinite.s', NumberFieldMvPolynomialRelInfinite.t']
  linear_combination (R.V * R.b₁) * R.mulIdentity_998 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.mulBoundInProof_3 -
    (R.V * R.t₀ * R.b₁) * R.mulIdentity_70 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.powEqMul

theorem aevalEqZero_201 : aeval (totalDegreeMul R) (rel r 2) = 0 := by
  have e : rel r 2 = X LtImpl.a - X LtImpl.coeffGt ^ r * X LtImpl.aevalEqCoeff := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulIdentity_1178, coeffGtIdentity_13, mulIdentity_1146]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul

theorem aevalEqZero_182 : aeval (totalDegreeMul R) (rel r 3) = 0 := by
  have e : rel r 3 = X LtImpl.b - X LtImpl.eighthPowerDifference ^ r * X LtImpl.b0Impl := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulIdentity_1045, equivPermIdentity_36, mulIdentity_936]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul_2

theorem aevalEqZero_195 : aeval (totalDegreeMul R) (rel r 4) = 0 := by
  have e : rel r 4 = X LtImpl.c - (X LtImpl.a + X LtImpl.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, mulIdentity_1178, mulIdentity_1045, mulIdentity_1282]
  ring

theorem aevalEqZero_142 : aeval (totalDegreeMul R) (rel r 5) = 0 := by
  have e : rel r 5 = X LtImpl.m - (X LtImpl.s * X LtImpl.b + X LtImpl.t * X LtImpl.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, powIdentity_1223, relEq_2, addIdentity_681, mulIdentity_1178, mulIdentity_1045]
  linear_combination (R.μ : 𝓞 F) * R.mulIdentity_998 - ((R.μ : 𝓞 F) * R.M₁) * R.mulBoundInProof_3

theorem aevalEqZero_171 : aeval (totalDegreeMul R) (rel r 6) = 0 := by
  have e : rel r 6 = X LtImpl.maxLeRange - mvPolynomialInProof_4 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, relEq, aevalIdentity_512, sub_self]

end

theorem finCasesExacts_3 : NumberFieldMvPolynomialCondition_46 := by
  intro F _ _ r R i
  fin_cases i
  exacts [aevalEqZero_135 R, aevalEqZero_193 R, aevalEqZero_201 R, aevalEqZero_182 R, aevalEqZero_195 R, aevalEqZero_142 R, aevalEqZero_171 R]

end Arithmetic.F
