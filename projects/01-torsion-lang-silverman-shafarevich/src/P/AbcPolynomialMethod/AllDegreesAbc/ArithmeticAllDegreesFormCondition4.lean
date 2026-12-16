import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Module
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

abbrev ArithmeticAllDegreesFormCarrier (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def mvPolynomialInProof_33 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (ArithmeticAllDegreesFormCarrier r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def mvPolynomialInProof_46 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure NumberFieldMvPolynomialRelInlData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolynomialInProof_33 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  castNonnegDivNonneg : r * varLocalHeight s₀ ≤ o ∧ varLocalHeight n₀ ≤ o ∧ varLocalHeight M ≤ o ∧ ∀ i, varLocalHeight (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : varLocalHeight (z (.inl 0)) ≤ h + o ∧ varLocalHeight (z (.inl 1)) ≤ h + o ∧ h - o ≤ normFinrank (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ q * h - A + o ∧ varLocalHeight (z (.inl 3)) ≤ A + o
  mvPolynomialInProof_4 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ normFinrank (z (.inl 7))
  all : ∀ l, varLocalHeight (z l) ≤ (K + q + 1) * (h + o)

def logFinrank_7 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + cfInProof F))

def NumberFieldMvPolynomialCondition_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    logFinrank_7 q r F H ≤ AbcStatement.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      NumberFieldMvPolynomialRelInlData q r K (mvPolynomialInProof_46 j G) (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntValuation_2 q G a b) A (logFinrank_7 q r F H) z s₀ n₀ M

def ArithmeticAllDegreesFormCondition_29 (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, HouseConditionCondition B → ArithmeticAllDegreesFormCondition_94 (Φ B)

theorem addGtFactorial {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : HouseConditionCondition B) (h₁ : ArithmeticAllDegreesFormCondition_29 Φ)
    (h₂ : ArithmeticAllDegreesFormCondition_92) (h₃ : NumberFieldFactorialCondition_2) : ArithmeticAllDegreesFormCondition_87 (fun n => Φ B 3 (n + 1)) ∧
      AbcStatementRelativeInequalityAt_4 fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : ArithmeticAllDegreesFormCondition_87 fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, factorialGt_7 h₃ h⟩

end Arithmetic.AllDegreesForm
