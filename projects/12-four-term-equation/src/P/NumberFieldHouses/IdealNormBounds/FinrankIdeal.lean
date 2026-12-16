import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

structure NumberFieldMvPolynomialRelInfinite (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  arithmeticActionDistBound : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  submoduleInProof_54 : Fin (r ^ 2 + 1) → 𝓞 F
  sumLeMul : ℤ
  nb : ℤ
  notBallCountable : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  mulBoundInProof : ℤ
  constantCoeffEqAdd : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  singleIdentity : (sumLeMul : 𝓞 F) * a = (∏ j, arithmeticActionDistBound j ^ ex r j) * a₂
  evalIdentity : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  polynomialEqMvPolynomial : (notBallCountable : 𝓞 F) * c = (∏ j, submoduleInProof_54 j ^ ex r j) * c₂
  eα : ζ * α = mulBoundInProof
  eβ : ξ * β = constantCoeffEqAdd
  mulBoundInProof_3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : sumLeMul ≠ 0 ∧ nb ≠ 0 ∧ notBallCountable ≠ 0 ∧ mulBoundInProof ≠ 0 ∧ constantCoeffEqAdd ≠ 0 ∧ M₀ ≠ 0

namespace NumberFieldMvPolynomialRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldMvPolynomialRelInfinite F r)
def M₁ : ℤ := R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.arithmeticActionDistBound j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.submoduleInProof_54 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂
def c₁ : 𝓞 F := (R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))
end NumberFieldMvPolynomialRelInfinite

def totalDegreeMul {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldMvPolynomialRelInfinite F r) : LtImpl r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.arithmeticActionDistBound, R.ub, R.submoduleInProof_54] vj.1 vj.2

def LogFinrankCondition_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - uniqueFactorizationMonoidInProof (Ideal.span {y}) ≤ normFinrank (∏ j, u j ^ (ex r j - 1))

def LogFinrankCondition_3 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧ varLocalHeight (y * ζ ^ r) ≤ normFinrank y / finrank ℚ F + r * logDiscr F ∧
    varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F

structure NumberFieldAbcStatementLogDiscrData {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldMvPolynomialRelInfinite F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  toAffinePoint : varLocalHeight R.c ≤ AbcStatement.ht X + logDiscr F
  boundedDegreePolynomial : varLocalHeight R.a ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)
  bbImpl : varLocalHeight (R.c - R.a) ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1
  notBallCountable : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ normFinrank R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * logDiscr F
  idealMembership : uniqueFactorizationMonoidInProof (Ideal.span {R.a}) + uniqueFactorizationMonoidInProof (Ideal.span {R.c - R.a}) + uniqueFactorizationMonoidInProof (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F * logDiscr F)
  mulBoundInProof : LogFinrankCondition_2 r R.arithmeticActionDistBound R.sumLeMul R.a
  constantCoeffEqAdd : LogFinrankCondition_2 r R.ub R.nb (R.c - R.a)
  sc : LogFinrankCondition_2 r R.submoduleInProof_54 R.notBallCountable R.c
  mulBoundInProof_39 : LogFinrankCondition_3 r R.ζ R.α R.mulBoundInProof R.a
  finrankInProof_3 : LogFinrankCondition_3 r R.ξ R.β R.constantCoeffEqAdd (R.c - R.a)
  hLogBound_16 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
  hFinrankBound : varLocalHeight R.s₀ ≤ finrank ℚ F * varLocalHeight R.c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F

def NumberFieldMvPolynomialCondition_82 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : NumberFieldMvPolynomialRelInfinite F r, NumberFieldAbcStatementLogDiscrData R X

def NumberFieldMvPolynomialCondition_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : NumberFieldMvPolynomialRelInfinite F r) (i : Fin 7),
  aeval (totalDegreeMul R) (rel r i) = 0

def NumberFieldAbcStatementCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumberFieldMvPolynomialRelInfinite F r),
  NumberFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) (totalDegreeMul R)

def NumberFieldFinrankCondition_237 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : NumberFieldMvPolynomialRelInfinite F r),
  NumberFieldAbcStatementLogDiscrData R X → (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  (∀ x, varLocalHeight (totalDegreeMul R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
  (∀ x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.a, LtImpl.b, LtImpl.c} : Set (LtImpl r)), varLocalHeight (totalDegreeMul R x) ≤ AbcStatement.ht X + arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) ∧
  (varLocalHeight (totalDegreeMul R LtImpl.coeffGt) ≤ AbcStatement.ht X / r + arithmeticInProof_18 (finrank ℚ F) r * logDiscr F ∧
    varLocalHeight (totalDegreeMul R LtImpl.eighthPowerDifference) ≤ AbcStatement.ht X / r + arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) ∧
  varLocalHeight (totalDegreeMul R LtImpl.m) ≤ arithmeticInProof_18 (finrank ℚ F) r * logDiscr F

def NumberFieldAbcStatementCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumberFieldMvPolynomialRelInfinite F r),
  NumberFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  totalDegreeMul R LtImpl.c ≠ 0 ∧ totalDegreeMul R LtImpl.m ≠ 0 ∧
  finrank ℚ F * (AbcStatement.ht X - arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) ≤ intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.c)) ∧
  finrank ℚ F * (varLocalHeight (totalDegreeMul R LtImpl.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtImpl.b0Impl) + AbcStatement.ht X * (δ - 6 / r) - arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) ≤
    intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.maxLeRange)) ∧
  intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.maxLeRange)) ≤ 10 * finrank ℚ F * AbcStatement.ht X

def ArithmeticConditionCondition_31 : Prop := NumberFieldInfinitePlaceCondition_25 → CastRingHomSeparableCondition_2 → ArithmeticCondition → NumberFieldLogCondition_30 → NumberFieldLogCondition_8 → NumberFieldMvPolynomialCondition_82
def FinrankCondition_9 : Prop := MaxDerivationCondition → NumberFieldFinrankCondition_237
def FinrankCondition_11 : Prop := MaxDerivationCondition → NumberFieldAbcStatementCondition_5

end Arithmetic.F
