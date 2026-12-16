module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.SizeCalculus

def MvPolynomialDerivationCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (matrixMvPolynomial_13 T ρ).det else 0

def ArithmeticVariantsCondition_83 : Prop := MvPolynomialAevalCondition_36 → MvPolynomialDerivationCondition_2 → CharZeroDerivationCondition_6 →
  MvPolynomialBoundedDegreeCondition_15 → MvPolynomialEvalCondition_28 → PrimeCharPCondition_26

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
