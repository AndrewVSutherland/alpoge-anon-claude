module
public import P.DiophantineApplications.CurveFunctionFields.AlgebraMapIdeal

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Module Polynomial Corollaries.Curves

def NumberFieldFinrankCondition_367 (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (MvPolynomialCarrier_4 n)) (f : MvPolynomialCarrier_4 n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g →
      ∀ (G : F[X][X]) (t y : K), IsModel G t y → DegreeLe G n → MvPolynomialAevalCondition_28 I f (supportInProof n G) →
        ∀ J : ℝ, height G ≤ J →
          (N : ℕ∞) < {O ∈ pointsImpl F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            AbcStatement.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), IsModel G' t' y' ∧ DegreeLe G' n₀ ∧
            height G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_347 (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (MvPolynomialCarrier_4 n)) (f : MvPolynomialCarrier_4 n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g →
      ∀ (G : F[X][X]) (t y : K), IsModel G t y → DegreeLe G n → MvPolynomialAevalCondition_28 I f (supportInProof n G) →
        {O ∈ pointsImpl F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement.ht a ≤ A * (height G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def IdealIsPrimeCondition_10 : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ℘.IsPrime → ∃ f ∉ ℘, NumberFieldFinrankCondition_367 𝒟 g n₀ n A η ℘ f) → NumberFieldFinrankCondition_367 𝒟 g n₀ n A η ⊥ 1

def IdealIsPrimeCondition_9 : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ NumberFieldFinrankCondition_347 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ NumberFieldFinrankCondition_347 𝒟 g n N A ⊥ 1

def IdealIsPrimeCondition_11 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ℘.IsPrime → ∃ f ∉ ℘, NumberFieldFinrankCondition_367 𝒟 g n₀ n A η ℘ f

def NumberFieldLogCondition_7 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ NumberFieldFinrankCondition_347 𝒟 g n N A ℘ f

def IdealIsPrimeCondition_5 : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g → IsModel G t y → DegreeLe G n → ¬ MvPolynomialAevalCondition_28 ℘ f (supportInProof n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosureFractionRingCarrier ℘) K) (t y : K), IsCurveFunctionField (AlgebraicClosureFractionRingCarrier ℘) K ∧
    Corollaries.Curves.functionFieldGenus (AlgebraicClosureFractionRingCarrier ℘) K = g ∧ IsModel (algebraMapIdeal_2 ℘) t y

def IdealIsPrimeCondition_6 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (AlgebraicClosureFractionRingCarrier ℘) K] (t y : K),
    IsCurveFunctionField (AlgebraicClosureFractionRingCarrier ℘) K → Corollaries.Curves.functionFieldGenus (AlgebraicClosureFractionRingCarrier ℘) K = g → IsModel (algebraMapIdeal_2 ℘) t y →
      ∃ f ∉ ℘, NumberFieldFinrankCondition_367 𝒟 g n₀ n A η ℘ f

def IdealIsPrimeCondition_7 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (AlgebraicClosureFractionRingCarrier ℘) K] (t y : K),
    IsCurveFunctionField (AlgebraicClosureFractionRingCarrier ℘) K → Corollaries.Curves.functionFieldGenus (AlgebraicClosureFractionRingCarrier ℘) K = g → IsModel (algebraMapIdeal_2 ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ NumberFieldFinrankCondition_347 𝒟 g n N A ℘ f

def ArithmeticCondition_602 : Prop := ∀ 𝒟 : Set ℕ, IdealIsPrimeCondition_5 → IdealIsPrimeCondition_6 𝒟 → IdealIsPrimeCondition_11 𝒟

def ArithmeticCondition_615 : Prop := ∀ 𝒟 : Set ℕ, IdealIsPrimeCondition_5 → IdealIsPrimeCondition_7 𝒟 → NumberFieldLogCondition_7 𝒟

end Arithmetic.CurveFunctionFields
