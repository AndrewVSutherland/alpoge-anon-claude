import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def uniqueFactorizationMonoidInProof {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def maxLeRange {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def mvPolynomialChart (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def arithmeticAbelianHeights_7 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def arithmeticInProof_18 (d r : ℕ) : ℕ := 100 * (arithmeticAbelianHeights_7 d + (d + 1) * r ^ 4)

def NumberFieldLogDiscrCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F

def MaxDerivationCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧
  (x ≠ 0 → 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * varLocalHeight x) ∧ (x ≠ 0 → y ≠ 0 → normFinrank (x * y) = normFinrank x + normFinrank y) ∧
  ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intLogHeight n ∧ normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def NumberFieldIdealCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w

def NumberFieldFinrankCondition_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    normFinrank c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def NumberFieldInfinitePlaceCondition_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    varLocalHeight c ≤ AbcStatement.ht X + logDiscr F ∧ varLocalHeight a ≤ AbcStatement.ht X + logDiscr F + B ∧ varLocalHeight (c - a) ≤ AbcStatement.ht X + logDiscr F + B + 1 ∧
    finrank ℚ F * (AbcStatement.ht X - B) ≤ normFinrank c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * logDiscr F

def CastRingHomSeparableCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  uniqueFactorizationMonoidInProof (Ideal.span {a}) + uniqueFactorizationMonoidInProof (Ideal.span {c - a}) + uniqueFactorizationMonoidInProof (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def PairwiseCoprimeCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorizationMonoidInProof I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def ArithmeticCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - uniqueFactorizationMonoidInProof (Ideal.span {y}) ≤ normFinrank (∏ j, u j ^ (ex r j - 1))

def NumberFieldLogCondition_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ normFinrank y / finrank ℚ F + r * logDiscr F ∧ varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F

def NumberFieldLogCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F ∧
    varLocalHeight s ≤ finrank ℚ F * varLocalHeight c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F

def NumberFieldAlgebraMapCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y

def NumberFieldAbcStatementCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (maxLeRange X) ∧ AbcStatement.ht (maxLeRange X) ≤ 2 * AbcStatement.ht X + 5

def NumberFieldAbcStatementCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement.logarithmicRadical (maxLeRange X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2

def ArithmeticCondition_161 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖mvPolynomialChart^[i] z‖ →
  ‖mvPolynomialChart^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def BoundedDegreeImpl : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → 5 ≤ AbcStatement.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcStatement.ht x ≤ AbcStatement.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X

def RedData : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  ∃ z : LtImpl r → 𝓞 F, RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticInProof_18 (finrank ℚ F) r * logDiscr F) z

def BoundedDegreeCondition_14 : Prop := NumberFieldAlgebraMapCondition → NumberFieldAbcStatementCondition_8
def BoundedDegreeCondition_4 : Prop := NumberFieldAbcStatementCondition_8 → NumberFieldAbcStatementCondition_3 → ArithmeticCondition_161 → BoundedDegreeImpl
def ArithmeticConditionCondition_43 : Prop := NumberFieldIdealCondition_8 → NumberFieldFinrankCondition_62 → MaxDerivationCondition → NumberFieldInfinitePlaceCondition_25
def ArithmeticConditionCondition_4 : Prop := PairwiseCoprimeCondition → NumberFieldIdealCondition_8 → MaxDerivationCondition → ArithmeticCondition
def ArithmeticCondition_272 : Prop := NumberFieldIdealCondition_8 → MaxDerivationCondition → NumberFieldLogCondition_30

end Arithmetic.F
