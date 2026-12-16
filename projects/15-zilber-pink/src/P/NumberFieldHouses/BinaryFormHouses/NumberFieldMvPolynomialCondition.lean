import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition4
import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def logInProof_25 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExp F)

def logFinrank_3 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + cfInProof F

def evalInl {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvPolynomialInProof_46 j G)

def NumberFieldLogCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ cfInProof F ∧ 2 ≤ finrankExp F ∧
  logInProof_25 F ≤ 2 * logFinrank_3 F ∧ 1 ≤ logFinrank_3 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def NumberFieldNormFinrankCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ normFinrank x ∧ normFinrank x ≤ varLocalHeight x ∧ normFinrank (x * y) = normFinrank x + normFinrank y ∧
  (∀ k : ℕ, normFinrank (x ^ k) = k * normFinrank x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x

def NumberFieldLogCondition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ logFinrank_7 q r F H

def NumberFieldInfinitePlaceCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logInProof_25 F

def NumberFieldLogCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ varLocalHeight s₀ ≤ 2 * logInProof_25 F ∧
    r * varLocalHeight β ≤ varLocalHeight y - normFinrank y + r * logInProof_25 F ∧ varLocalHeight (y * ζ ^ r) ≤ normFinrank y + 2 * r * logInProof_25 F

def NumberFieldLogCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    varLocalHeight n₀ ≤ (r ^ 4 + 1) * logInProof_25 F ∧ varLocalHeight y' ≤ varLocalHeight y + (r ^ 4 + 1) * logInProof_25 F ∧
    (∀ j, varLocalHeight (u j) ≤ normFinrank y + logInProof_25 F) ∧ varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ normFinrank y + r ^ 4 * logInProof_25 F ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {y}) / finrank ℚ F ≤
      normFinrank (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def NumberFieldInfinitePlaceCondition_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    varLocalHeight ζ' ≤ varLocalHeight φ + logInProof_25 F ∧ varLocalHeight ρ' ≤ varLocalHeight β + varLocalHeight s₀ + logInProof_25 F

def NumberFieldInfinitePlaceCondition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ varLocalHeight M ≤ 2 * logInProof_25 F ∧ varLocalHeight t' ≤ varLocalHeight x + logInProof_25 F ∧
    varLocalHeight s' ≤ varLocalHeight y + 3 * logInProof_25 F

def NumberFieldMvPolynomialCondition_66 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvPolynomialInProof_46 j G) ≠ 0 ∧ eval ![x, y] (mvPolynomialInProof_46 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    varLocalHeight x ≤ AbcStatement.ht ((a : F) / b) + logInProof_25 F + Real.log (finrank ℚ F + q + 1) ∧
    varLocalHeight y ≤ AbcStatement.ht ((a : F) / b) + logInProof_25 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F ∧
    varLocalHeight (eval ![x, y] (mvPolynomialInProof_46 j G)) ≤ H + Real.log (q + 1) + q * (AbcStatement.ht ((a : F) / b) + logInProof_25 F) ∧
    Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {eval ![x, y] (mvPolynomialInProof_46 j G)}) / finrank ℚ F ≤ heightOneSpectrumIntValuation_2 q G a b + logInProof_25 F ∧
    ∀ i, varLocalHeight ((mvPolynomialInProof_46 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure NumberFieldMvPolynomialRelInfinite {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolynomialInProof_33 r K (mvPolynomialInProof_46 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvPolynomialInProof_46 j G) ≠ 0
  iffBasicOpen : evalInl j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, varLocalHeight ((mvPolynomialInProof_46 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : varLocalHeight s₀ ≤ 2 * logInProof_25 F ∧ varLocalHeight n₀ ≤ (r ^ 4 + 1) * logInProof_25 F ∧ varLocalHeight M ≤ 2 * logInProof_25 F
  value : varLocalHeight (evalInl j G z) ≤ H + Real.log (q + 1) + q * (h + logInProof_25 F)
  point : varLocalHeight (z (.inl 0)) ≤ h + logInProof_25 F + Real.log (finrank ℚ F + q + 1) ∧ varLocalHeight (z (.inl 1)) ≤ h + logInProof_25 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ varLocalHeight (evalInl j G z) - normFinrank (evalInl j G z) + r * logInProof_25 F ∧
    varLocalHeight (z (.inl 3)) ≤ normFinrank (evalInl j G z) + 2 * r * logInProof_25 F
  mvPolynomialInProof_4 : K * normFinrank (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * normFinrank (evalInl j G z) - N - logInProof_25 F) ≤
    normFinrank (z (.inl 7))
  hInlBound : varLocalHeight (z (.inl 7)) ≤ K * varLocalHeight (z (.inl 0)) + normFinrank (evalInl j G z) + r ^ 4 * logInProof_25 F
  sizes : varLocalHeight (z (.inl 4)) ≤ varLocalHeight (z (.inl 7)) + logInProof_25 F ∧ varLocalHeight (z (.inl 5)) ≤ varLocalHeight (z (.inl 2)) + 3 * logInProof_25 F ∧
    varLocalHeight (z (.inl 6)) ≤ varLocalHeight (evalInl j G z) + (r ^ 4 + 1) * logInProof_25 F ∧
    varLocalHeight (z (.inl 8)) ≤ varLocalHeight (z (.inl 1)) + 3 * logInProof_25 F ∧ varLocalHeight (z (.inl 9)) ≤ varLocalHeight (z (.inl 0)) + logInProof_25 F ∧
    ∀ i, varLocalHeight (z (.inr i)) ≤ normFinrank (evalInl j G z) + logInProof_25 F

def NumberFieldMvPolynomialCondition_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    NumberFieldMvPolynomialRelInfinite q r K G H (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntValuation_2 q G a b) j z s₀ n₀ M

def NumberFieldMvPolynomialCondition_60 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → logFinrank_7 q r F H ≤ h →
  NumberFieldMvPolynomialRelInfinite q r K G H h N j z s₀ n₀ M →
  NumberFieldMvPolynomialRelInlData q r K (mvPolynomialInProof_46 j G) h N (normFinrank (evalInl j G z)) (logFinrank_7 q r F H) z s₀ n₀ M

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
