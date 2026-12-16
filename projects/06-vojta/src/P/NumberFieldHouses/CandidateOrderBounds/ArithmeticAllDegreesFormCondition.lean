import P.NumberFieldHouses.CandidateOrderBounds.PrimeIsUnitCondition
import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.BinaryForms

def MvPolynomialMvPolynomialCondition_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (mvPolynomialInProof_33 r K G s₀ n₀ M i) = mvPolynomialInProof_33 r K (map f G) (f s₀) (f n₀) (f M) i

def NumberFieldMvPolynomialCondition_84 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, varLocalHeight (G.coeff c) ≤ o) → r * varLocalHeight s₀ ≤ o → varLocalHeight n₀ ≤ o → varLocalHeight M ≤ o →
    ∀ i, (mvPolynomialInProof_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, varLocalHeight ((mvPolynomialInProof_33 r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def NumberFieldExpCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ normFinrank x ≤ varLocalHeight x

def PrimeIsUnitCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (X a ^ E)) ≠ 0

def NumberFieldMvPolynomialCondition_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvPolynomialInProof_46 j G) ≠ 0 → 0 ≤ B →
    (∀ i, varLocalHeight ((mvPolynomialInProof_46 j G).coeff i) ≤ B) →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialInProof_7 (mvPolynomialInProof_46 j G) + w * Polynomial.derivative (polynomialInProof_7 (mvPolynomialInProof_46 j G)) = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B + 1)

def NumberFieldPrimeCondition_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ wittVectorSubfield_16) → ∃ θ : Fin q → WittVectorSubfieldCarrier p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvPolynomialInProof_67 (σ (eval ![0, 1] G)) θ

def arithmeticAllDegreesForm_5 (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  arithmeticAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n

def maxCandidateOrder_2 (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxCandidateOrder q n) ^ 5 * (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q n) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) + 9 + B (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)) +
    B (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)

def ArithmeticAllDegreesFormCondition_98 : Prop :=
  NumberFieldMvPolynomialCondition_14 → PrimeIsUnitCondition → NumberFieldLogCondition → ∀ (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    IhCasesCondition q s memSupportIffCoeffSum kf → HouseConditionCondition B → NumberFieldMvPolynomialCondition_15 q (1 / (n + 1)) (maxCandidateOrder_2 B s memSupportIffCoeffSum kf q n)

def ArithmeticAllDegreesFormCondition_90 : Prop :=
  MvPolynomialMvPolynomialCondition_3 → NumberFieldMvPolynomialCondition_84 → NumberFieldExpCondition_2 → PrimeIsUnitCondition_2 → NumberFieldMvPolynomialCondition_81 → NumberFieldPrimeCondition_17 → ArithmeticAllDegreesFormCondition_98

end Arithmetic.AllDegreesForm.BinaryForms
