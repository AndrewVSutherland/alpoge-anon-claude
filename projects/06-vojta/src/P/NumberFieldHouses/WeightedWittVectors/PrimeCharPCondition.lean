import P.NumberFieldHouses.WeightedWittVectors.WittVectorBeta

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_85)
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter residualByPow depInProof_2)

def PrimeWittVectorCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * asIdealEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : idealMvPowerSeries K (arithmeticInProof_2 r m),
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] (D p K I P) =
        grpOver_2 p K r m y ^ N * R

def PrimeCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) (Q R : idealMvPowerSeries K (arithmeticInProof_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ →
    R ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (γ - N * ω y)

def PrimeInjectiveCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

def PrimeMvPolynomialCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (D' Λ Γ : ℝ),
    P ∈ submoduleDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D')

def PrimeWittVectorCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def PrimeWittVectorCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalIdentity_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def PrimeWittVectorCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (E' : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] E' = grpOver_2 p K r m y ^ N * R

def PrimeCharPCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (ρ j)) ∈ submoduleInProof_76 p K r m k ρ

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
