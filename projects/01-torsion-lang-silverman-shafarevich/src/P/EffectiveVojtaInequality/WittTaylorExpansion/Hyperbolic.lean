module
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticImpl
open NumberField IsDedekindDomain Module Polynomial AbcStatement

section
variable {F : Type} [Field F] [NumberField F]

def l1InProof (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def logDiscr_14 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def ValuationCondition {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def heightOneSpectrumValuation_4 {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ ValuationCondition b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ValuationConditionValuationCondition_13 {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, ValuationCondition b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def HyperbolicImpl (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def HyperbolicNumberFieldCondition (m d : ℕ) (C : ℝ) : Prop := ∀ N, HyperbolicImpl N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logDiscr_14 F + 200 * m ^ 2 * (l1InProof f + 1) + C

def LeadInlCarrier : Prop := ∀ m d, ∃ C, HyperbolicNumberFieldCondition m d C
def ComputableCondition_146 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, HyperbolicNumberFieldCondition m d (C m d)

def SharpInequalityAtCondition_3 (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAt d ε C

def NumberFieldInjectiveCondition_29 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → ValuationConditionValuationCondition_13 b 2 α x → SharpInequalityAtCondition_3 (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (heightOneSpectrumValuation_4 b + logDiscr_14 F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def NumberFieldInjectiveCondition_27 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → ValuationConditionValuationCondition_13 b 3 α x → SharpInequalityAtCondition_3 (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (heightOneSpectrumValuation_4 b + logDiscr_14 F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def NumberFieldInjectiveCondition_21 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → ValuationConditionValuationCondition_13 b n α x →
    SharpInequalityAtCondition_3 (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (heightOneSpectrumValuation_4 b + logDiscr_14 F + 1) + C + 3 * ∑ i, ht (α i) + 10

def FactorialCondition_25 : Prop := ∀ (m d : ℕ) (C : ℝ), SharpInequalityAtCondition_3 (54 * m.factorial * d) (1 / 67) C → HyperbolicNumberFieldCondition m d (17 * C)

def NumberFieldAlgebraMapCondition : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def NumberFieldHeightOneSpectrum_110 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def NumberFieldHeightOneSpectrum_27 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    logDiscr_14 L ≤ logDiscr_14 F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def NumberFieldAlgebraMapCondition_9 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, ValuationCondition b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    heightOneSpectrumValuation_4 (algebraMap F L ∘ b) + logDiscr_14 L ≤ heightOneSpectrumValuation_4 b + logDiscr_14 F + Real.log n
def ArithmeticSuperellipticCondition_7 : Prop := NumberFieldHeightOneSpectrum_110 → NumberFieldHeightOneSpectrum_27 → NumberFieldAlgebraMapCondition_9

def NumberFieldValuationCondition_6 : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, ValuationCondition b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      heightOneSpectrumValuation_4 (algebraMap F L ∘ b) + logDiscr_14 L ≤ heightOneSpectrumValuation_4 b + logDiscr_14 F + k * Real.log n
def ArithmeticSuperellipticCondition_6 : Prop := NumberFieldAlgebraMapCondition_9 → NumberFieldValuationCondition_6

def NumberFieldAlgebraMapCondition_10 : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), ValuationConditionValuationCondition_13 b n α x →
    ValuationConditionValuationCondition_13 (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def DisjointSubgroupEquivCondition {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def NumberFieldValuationCondition_7 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, ValuationCondition b v → DisjointSubgroupEquivCondition (v.valuation F) k u) →
    logarithmicRadical u ≤ heightOneSpectrumValuation_4 b + (3 * ht u + Real.log 2) / k

def ValuationWithZeroCondition_4 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    DisjointSubgroupEquivCondition v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def ValuationWithZeroCondition_5 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    DisjointSubgroupEquivCondition v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def ArithmeticSuperellipticCondition_5 : Prop := NumberFieldAlgebraMapCondition → NumberFieldValuationCondition_6 → NumberFieldAlgebraMapCondition_10 → NumberFieldValuationCondition_7 → ValuationWithZeroCondition_4 → NumberFieldInjectiveCondition_29
def ArithmeticSuperellipticCondition_3 : Prop := NumberFieldAlgebraMapCondition → NumberFieldValuationCondition_6 → NumberFieldAlgebraMapCondition_10 → NumberFieldValuationCondition_7 → ValuationWithZeroCondition_5 → NumberFieldInjectiveCondition_27
def ArithmeticSuperellipticCondition_2 : Prop := NumberFieldAlgebraMapCondition → NumberFieldValuationCondition_7 → NumberFieldInjectiveCondition_21

def NumberFieldAevalCondition_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    logDiscr_14 L ≤ logDiscr_14 F + f.natDegree * (l1InProof f + 2)
def ArithmeticSuperellipticCondition_4 : Prop := NumberFieldAlgebraMapCondition → NumberFieldHeightOneSpectrum_110 → NumberFieldHeightOneSpectrum_27 → NumberFieldAevalCondition_3

def NumberFieldSquarefreeCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ l1InProof f + 1) ∧ logDiscr_14 L ≤ logDiscr_14 F + f.natDegree ^ 2 * (l1InProof f + 2)
def ArithmeticSuperellipticCondition : Prop := NumberFieldAlgebraMapCondition → NumberFieldAevalCondition_3 → NumberFieldSquarefreeCondition

def NumberFieldCondition_56 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ heightOneSpectrumValuation_4 b ∧ heightOneSpectrumValuation_4 b ≤ 2 * ∑ i, ht (b i)

def FactorialConditionComputable : Prop := NumberFieldAlgebraMapCondition → NumberFieldSquarefreeCondition → NumberFieldCondition_56 → NumberFieldInjectiveCondition_29 → NumberFieldInjectiveCondition_27 → NumberFieldInjectiveCondition_21 → FactorialCondition_25
def subringWittVector : Prop := FactorialCondition_25 → (SharpInequalityAtCondition → LeadInlCarrier) ∧ (ComputableSharpInequalityAtCondition → ComputableCondition_146)

end Arithmetic.SuperellipticImpl
