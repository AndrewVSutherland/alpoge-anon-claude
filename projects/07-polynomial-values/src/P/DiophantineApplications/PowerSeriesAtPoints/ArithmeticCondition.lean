module
public import P.DiophantineApplications.PowerSeriesAtPoints.ArithmeticCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial Corollaries.Curves

def IdealIsPrimeCondition_3 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosureFractionRingCarrier ℘) K) (t y : K), IsModel (algebraMapIdeal_2 ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      IsModel G t y → DegreeLe G n → ¬ MvPolynomialAevalCondition_28 ℘ f (supportInProof n G)

def IdealIsPrimeCondition_2 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (AlgebraicClosureFractionRingCarrier ℘) K] (t y : K), IsModel (algebraMapIdeal_2 ℘) t y → ¬ IsCurveFunctionField (AlgebraicClosureFractionRingCarrier ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → IsModel G t' y' → DegreeLe G n → ¬ MvPolynomialAevalCondition_28 ℘ f (supportInProof n G)

def IdealIsPrimeCondition_8 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvPolynomialCarrier_4 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (AlgebraicClosureFractionRingCarrier ℘) K] (t y : K), IsModel (algebraMapIdeal_2 ℘) t y → IsCurveFunctionField (AlgebraicClosureFractionRingCarrier ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → IsModel G t' y' → DegreeLe G n → MvPolynomialAevalCondition_28 ℘ f (supportInProof n G) →
        functionFieldGenus F K' = functionFieldGenus (AlgebraicClosureFractionRingCarrier ℘) K

def ArithmeticCondition_635 : Prop := IdealIsPrimeCondition_3 → IdealIsPrimeCondition_2 → IdealIsPrimeCondition_8 → IdealIsPrimeCondition_5

end Arithmetic.CurveFunctionFields
