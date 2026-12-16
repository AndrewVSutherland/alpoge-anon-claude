import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def NumberFieldBasisCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), BasisFinrankHouseGramSchmidtData F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * expLog F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def NumberFieldMvPolynomialCondition_78 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  DegreeCoeffCondition 2 (mvPolynomialInProof_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def MvPolynomialExpCondition_3 : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  DegreeOfCoeffCondition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, DegreeOfCoeffCondition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCondition ℓ k P B → DegreeOfCoeffCondition ℓ k Q B' →
    DegreeOfCoeffCondition ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), DegreeOfCoeffCondition ℓ k P B →
    DegreeOfCoeffCondition ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → DegreeOfCoeffCondition ℓ k P B → DegreeOfCoeffCondition ℓ k' P B'

def ArithmeticAllDegreesFormCondition_62 : Prop :=
  NumberFieldBasisCondition_4 → NumberFieldMvPolynomialCondition_78 → MvPolynomialExpCondition_3 → ArithmeticAllDegreesFormCondition_32

end Arithmetic.AllDegreesForm
