import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def ConstantCoeffMvPolynomialCondition {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, DegreeCoeffCondition m (aeval Φ (aeval G η)) η ∧ DegreeCoeffCondition m (aeval G (aeval Φ η)) η

def NumberFieldFinProdFinEquivCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, RedBaseCondition m x → ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C x) ∧ DegreeOfCoeffCondition ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def NumberFieldFinrankCondition_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * finrankExp F * house (Δ : F) ≤ G → ∃ b, HouseFinrankCondition_2 b G ∧ ∀ i, Δ ∣ b i
def NumberFieldHouseCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logInProof_4 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicatorIdentity_2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    EqnMonicCondition s ℓ (2 * 10 ^ 6 * indicatorIdentity_2 F ^ 2 * (logInProof_4 F + Real.log (K + 1)))

def ArithmeticAllDegreesFormCondition_24 : Prop := NumberFieldIndicatorIdentity_3 → NumberFieldIndicatorIdentity_2 → NumberFieldExpCondition_4 → NumberFieldHouseCondition_8
def ArithmeticAllDegreesFormCondition_25 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47
def ArithmeticAllDegreesFormCondition_32 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldDifferentIdealCondition_2
def ArithmeticAllDegreesFormCondition_22 : Prop := IdealMvPolynomialCondition_19 → NumberFieldIdealCondition_9
def ArithmeticAllDegreesFormCondition_27 : Prop := NumberFieldIdealCondition_9 → NumberFieldSurjectiveCondition_2
def ArithmeticAllDegreesFormCondition_31 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47 → NumberFieldDifferentIdealCondition_2 → NumberFieldSurjectiveCondition_2 → NumberFieldMvPolynomialCondition_30
def ArithmeticAllDegreesFormCondition_30 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_59
def ArithmeticAllDegreesFormCondition_23 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_30 → NumberFieldMvPolynomialCondition_59 → NumberFieldMvPolynomialCondition_52
def ArithmeticAllDegreesFormCondition_20 : Prop := NumberFieldHouseCondition_8 → NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_52 → NumberFieldFinProdFinEquivCondition → NumberFieldIndicatorIdentity
def ArithmeticAllDegreesFormCondition_83 : Prop := NumberFieldDifferentIdealCondition_3 → NumberFieldSurjectiveCondition → NumberFieldDifferentIdealCondition
def ArithmeticAllDegreesFormCondition_79 : Prop := NumberFieldDifferentIdealCondition_3 → NumberFieldHeightOneSpectrum_11

end Arithmetic.AllDegreesForm
