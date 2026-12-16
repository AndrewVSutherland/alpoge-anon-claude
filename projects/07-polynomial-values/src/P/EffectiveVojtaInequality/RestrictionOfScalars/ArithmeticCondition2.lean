module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework MvPolynomial NumberField

def NumberFieldFinrankCondition_201 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F

def NumberFieldFinrankCondition_205 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, intLogHeight (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F

def NumberFieldPolynomialCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      intLogHeight Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)

def NumberFieldPolynomialCondition_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    Δ ≠ 0 → intLogHeight Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, intLogHeight (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F

def ArithmeticCondition_298 : Prop := NumberFieldFinrankCondition_201 → NumberFieldFinrankCondition_205 → NumberFieldPolynomialCondition_10 → NumberFieldPolynomialCondition_12 → NumberFieldFinrankCondition_95

end Arithmetic
