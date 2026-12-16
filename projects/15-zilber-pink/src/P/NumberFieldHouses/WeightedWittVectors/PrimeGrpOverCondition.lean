import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition2
import P.NumberFieldHouses.CandidateOrderBounds.PrimeIsUnitCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleInProof_143 submoduleMaxBeta submoduleMaxBeta_2 cardInProof inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeWittVectorCondition_2)

def submoduleSubfield_12 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittVectorSubfieldCarrier p) (θ : Fin n → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p)
    (τ : IhCases r → ℝ) : ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) :=
  submoduleSubfield_6 p (m + 1) k (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 g₀ θ) s₀ n₀ M) (inlInProof_19 r) (submoduleInProof_151 q s l m κ) τ
    (inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))

def MvPolynomialIsHomogeneousCondition_29 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X IhCases.polynomialMvPolynomial_4 ^ δ = aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h * Q₁ + X IhCases.polynomialMvPolynomial_4 ^ G * Q₂ +
        (X IhCases.inlInr_9 * X IhCases.polynomialMvPolynomial_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * Q₃

def PrimeLocalResolutionDataCondition : Prop := PrimeWittVectorCondition_2 → PrimeCharPCondition_22 → PrimeCharPCondition_37 → PrimeCharPCondition_15 → PrimeCharPCondition_44 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) h ∈ submoduleInProof_143 p (ResidueGeometry.PrimeFieldClosure p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) ∈
      (submoduleSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleInProof_76 p (ResidueGeometry.PrimeFieldClosure p) r m k (mvPolynomialWittVector_4 p (ResidueGeometry.PrimeFieldClosure p) r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      submoduleDep p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) 1 ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ)

def CardPrimeCondition_9 : Prop := PrimeCharPCondition_15 → MvPolynomialIsHomogeneousCondition_29 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4) ^ submoduleInProof_151 q s l m κ 1} ⊔
        submoduleInProof_76 p (ResidueGeometry.PrimeFieldClosure p) r m k (mvPolynomialWittVector_4 p (ResidueGeometry.PrimeFieldClosure p) r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h)}) *
      submoduleDep p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) 1 ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ)

def PrimeGrpOverCondition_2 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      grpOver p (arithmeticInProof_2 r m) K (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof 1 q r s l m κ : ℝ) ∧
      grpOver p (arithmeticInProof_2 r m) K (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈
        submoduleDep p (arithmeticInProof_2 r m) K τ (inlInProof_4 1 q r s l m κ (τ ∘ elimInl r) 1)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
