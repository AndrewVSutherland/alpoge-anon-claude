import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial Module IsDedekindDomain

def RedBaseCondition {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def logFinrank_4 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F)

def idealInProof_15 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def ArithmeticAllDegreesFormCondition_7 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, RedBaseCondition m (c : R)) ∧
  (∀ x y : R, RedBaseCondition m x → RedBaseCondition m y → RedBaseCondition m (x + y) ∧ RedBaseCondition m (x - y) ∧ RedBaseCondition m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → RedBaseCondition m x → RedBaseCondition m' x

def NumberFieldDifferentIdealCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def NumberFieldDifferentIdealCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  RedBaseCondition m (δ ^ m ^ 3 * x)

def KaehlerDifferentialCondition : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → RedBaseCondition 2 x

def NumberFieldHeightOneSpectrum_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ idealInProof_15 F → ¬ v.asIdeal ^ (e + 1) ∣ idealInProof_15 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end Arithmetic.AllDegreesForm
