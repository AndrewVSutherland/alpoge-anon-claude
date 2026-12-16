module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Range

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height MvPolynomial

def MvPolynomialSupportCoeffCondition_2 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q

def MvPolynomialSupportCoeffCondition : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q

def MvPolynomialSupportCoeffCondition_4 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), supportCoeff_2 (homogeneousComponent n P) ≤ supportCoeff_2 P

def MvPolynomialSupportCoeffCondition_3 : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, supportCoeff_2 (f v) ≤ L) → supportCoeff_2 (bind₁ f G) ≤ supportCoeff_2 G * L ^ G.totalDegree

def ArithmeticExplicitInequalities_12 : Prop := MvPolynomialSupportCoeffCondition_2 → MvPolynomialSupportCoeffCondition → MvPolynomialSupportCoeffCondition_3

def MvPolynomialArithmeticCondition : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, Arithmetic.V.EffectiveForm.Bounded (g i) (f i)) →
      Arithmetic.V.EffectiveForm.Bounded (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def ArithmeticExplicitInequalities_2 : Prop := MvPolynomialSupportCoeffCondition → MvPolynomialArithmeticCondition

def MvPolynomialAevalCondition_46 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ supportCoeff_2 P * R ^ P.totalDegree

def MvPolynomialDegreeOfCondition_8 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def MvPolynomialDegreeOfCondition_7 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (supportCoeff_2 P : ℝ) ≤ (M : ℝ) ^ n * V

def MvPolynomialTotalDegreeCondition_14 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl
