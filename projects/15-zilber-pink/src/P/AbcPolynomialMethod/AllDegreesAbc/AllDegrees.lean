import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module

def cfInProof (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def sizeMvPolynomial (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + cfInProof F)

def NumberFieldAbcStatementCondition_2 (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + sizeMvPolynomial B F

def ArithmeticAllDegreesFormCondition_87 (B : ℕ → ℕ) : Prop := ∀ n : ℕ, NumberFieldAbcStatementCondition_2 (1 / (n + 1)) (B n)

def AbcStatementRelativeInequalityAt_4 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.RelativeInequalityAt d (1 / (n + 1)) (A n)

def AllDegreesImpl : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcStatement.RelativeInequalityAt d ε A

def ComputableCondition_135 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ AbcStatementRelativeInequalityAt_4 A

def heightOneSpectrumIntValuation_2 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def NumberFieldMvPolynomialCondition_15 (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + sizeMvPolynomial B F ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntValuation_2 q G a b

def ArithmeticAllDegreesFormCondition_94 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → NumberFieldMvPolynomialCondition_15 q (1 / (n + 1)) (B q n)

def ArithmeticAllDegreesFormCondition_92 : Prop := ∀ n B : ℕ, NumberFieldMvPolynomialCondition_15 3 (1 / ((n + 1 : ℕ) + 1)) B → NumberFieldAbcStatementCondition_2 (1 / (n + 1)) B

def NumberFieldFactorialCondition_2 : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  sizeMvPolynomial B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldLogCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ cfInProof F ∧
  (∀ B B' : ℕ, B ≤ B' → sizeMvPolynomial B F ≤ sizeMvPolynomial B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ sizeMvPolynomial B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + cfInProof F) ≤ sizeMvPolynomial B F) ∧
  ∀ B c : ℕ, c * sizeMvPolynomial B F ≤ sizeMvPolynomial (c * B) F

theorem factorialGt_7 (h : NumberFieldFactorialCondition_2) {B : ℕ → ℕ} (hB : ArithmeticAllDegreesFormCondition_87 B) :
    AbcStatementRelativeInequalityAt_4 fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end Arithmetic.AllDegreesForm
