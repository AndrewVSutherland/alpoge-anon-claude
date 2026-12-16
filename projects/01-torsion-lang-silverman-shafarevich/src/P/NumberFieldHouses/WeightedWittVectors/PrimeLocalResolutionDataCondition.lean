module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition
public import P.NumberFieldHouses.WeightedWittVectors.MvPolynomialMvPolynomialCondition
public import P.NumberFieldHouses.WeightedWittVectors.InjectiveMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def cardInProof_10 (q r s l m κ : ℕ) : ℕ := cardInProof 1 q r s l m κ / 16

def mvPolynomialWittVector_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  hNeBoundedDegree (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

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
          submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * cardInProof_10 q r s l m κ : ℝ)

def PrimeLocalResolutionDataCondition : Prop := PrimeCharPCondition_44 → PrimeWittVectorCondition_2 → PrimeCharPCondition_22 → PrimeCharPCondition_37 → PrimeCharPCondition_15 → PrimeSubmoduleCondition_2 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : LocalResolutionData p (ResidueGeometry.PrimeFieldClosure p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (h i) ∈
        submoduleInProof_143 p (ResidueGeometry.PrimeFieldClosure p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithmeticInProof_34 d r m) _ (mvPolynomialInProof_43 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ 0) ∈
      (submoduleInProof_225 p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r (submoduleMaxBeta_2 q m)) τ (inlInProof_4 d q r s l m κ τ)
          (submoduleMaxBeta_3 d q s l m κ) 1 ⊔
        submoduleInProof_128 p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r (submoduleMaxBeta_2 q m))) *
      submoduleDep p (arithmeticInProof_34 d r m) _ 1 ((cardInProof d q r s l m κ / 2 : ℕ) : ℝ)

end Arithmetic.BinaryForms.WittVectorWeights
