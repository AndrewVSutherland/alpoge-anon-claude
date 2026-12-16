import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition
import P.NumberFieldHouses.WeightedWittVectors.PrimeLocalResolutionDataCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_78 submoduleInProof_143 submoduleMaxBeta submoduleInProof_99 submoduleInProof_77 submoduleMaxBeta_2 totalDegreeNatDegree cardInProof)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition PrimeDepCondition_3 PrimeWittVectorCondition_2 depInProof_2 cardInProof_10)
open Arithmetic.BinaryForms (InjectiveMvPolynomialCondition_2)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPolynomialInProof_93 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (IhCases r) K := ∏ j, X (IhCases.zMemRange j) ^ (ex r j - 1)

def PrimeCharPCondition_22 : Prop := PrimeCharPCondition_14 → PrimeDepCondition → PrimeWittVectorCondition_3 → PrimeWittVectorCondition_6 → PrimeDepCondition_3 → PrimeCondition_4 →
  InjectiveMvPolynomialCondition_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ : ℕ),
    P ∈ submoduleInProof_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ →
    ∃ Pt : idealMvPowerSeries K (arithmeticInProof_2 r m),
      grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P -
          grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt ∈
        submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof_10 q r s l m κ : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof_10 q r s l m κ : ℝ) ∧
      ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
          ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta)

def PrimeCharPCondition_37 : Prop := PrimeCharPCondition_14 → PrimeDepCondition → PrimeWittVectorCondition_3 → PrimeWittVectorCondition_6 → PrimeInjectiveCondition → InjectiveMvPolynomialCondition_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ : ℕ),
    P ∈ submoduleInProof_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ →
    ev K _ (aevalIdentity_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m} ⊔
          submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof_10 q r s l m κ : ℝ)

def PrimeCharPCondition_44 : Prop := PrimeWittVectorCondition_2 → PrimeCharPCondition_22 → PrimeCharPCondition_37 → PrimeCharPCondition_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submoduleInProof_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → idealMvPowerSeries K (arithmeticInProof_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
            grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j ∈
        submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * cardInProof_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 κ ∧ Pt j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * cardInProof_10 q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
            ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submoduleInProof_77 s l m} ⊔
            submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 (4 * cardInProof_10 q r s l m κ : ℝ)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
