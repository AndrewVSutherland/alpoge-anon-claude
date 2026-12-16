import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition4
import P.AbcPolynomialMethod.BinaryFormAbc.ResidualByPow
import P.NumberFieldHouses.CandidateOrderBounds.PrimeIsUnitCondition
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

abbrev IhCases (r : ℕ) : Type := ArithmeticAllDegreesFormCarrier r

namespace IhCases
variable {r : ℕ}
abbrev polynomialMvPolynomial_4 : IhCases r := .inl 0
abbrev valuationEqSubring : IhCases r := .inl 1
abbrev beta : IhCases r := .inl 2
abbrev sMemEval : IhCases r := .inl 3
abbrev zeta : IhCases r := .inl 4
abbrev inlLead : IhCases r := .inl 5
abbrev sumMemSubmodule_2 : IhCases r := .inl 6
abbrev lead : IhCases r := .inl 7
abbrev inlInr_9 : IhCases r := .inl 8
abbrev inlInr_12 : IhCases r := .inl 9
abbrev zMemRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases

abbrev arithmeticInProof_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aevalAevalIdentity (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) (ρ j)

def submoduleInProof_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  submoduleInProof_15 p K (m + 1) k (aevalAevalIdentity p K r m ρ)

def grpOver_2 (y : IhCases r) : idealMvPowerSeries K (arithmeticInProof_2 r m) := grpOver p (arithmeticInProof_2 r m) K (X y)

def aevalIdentity_29 : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4, aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring]

def mvPolynomialWittVector_4 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  mvPolynomialInProof_33 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity_29 p K r m) G

def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4)

end

def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPolynomial_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sMemEval) / q))

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_85)
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter residualByPow depInProof_2)

def PrimeWittVectorCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (y : IhCases r)
    (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * asIdealEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : idealMvPowerSeries K (arithmeticInProof_2 r m),
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U]
          (D p K I P) =
        grpOver_2 p K r m y ^ N * R

def PrimeCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ)
      (Q R : idealMvPowerSeries K (arithmeticInProof_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ →
    R ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (γ - N * ω y)

def PrimeInjectiveCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

def PrimeMvPolynomialCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (D' Λ Γ : ℝ),
    P ∈ submoduleDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D')

def PrimeWittVectorCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def PrimeWittVectorCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalIdentity_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def PrimeWittVectorCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (E' : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] E' =
        grpOver_2 p K r m y ^ N * R

def PrimeCharPCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (ρ j)) ∈ submoduleInProof_76 p K r m k ρ

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_78 submoduleInProof_143 submoduleMaxBeta submoduleInProof_99 submoduleInProof_77 submoduleMaxBeta_2 totalDegreeNatDegree cardInProof)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition PrimeDepCondition_3 PrimeWittVectorCondition_2 depInProof_2 cardInProof_10)
open Arithmetic.BinaryForms (InjectiveMvPolynomialCondition_2)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPolynomialInProof_93 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (IhCases r) K :=
  ∏ j, X (IhCases.zMemRange j) ^ (ex r j - 1)

def PrimeCharPCondition_22 : Prop := PrimeCharPCondition_14 → PrimeDepCondition → PrimeWittVectorCondition_3 → PrimeWittVectorCondition_6 → PrimeDepCondition_3 →
    PrimeCondition_4 →
  InjectiveMvPolynomialCondition_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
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

def PrimeCharPCondition_37 : Prop := PrimeCharPCondition_14 → PrimeDepCondition → PrimeWittVectorCondition_3 → PrimeWittVectorCondition_6 → PrimeInjectiveCondition →
    InjectiveMvPolynomialCondition_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ : ℕ),
    P ∈ submoduleInProof_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ →
    ev K _ (aevalIdentity_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m} ⊔
          submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof_10 q r s l m κ : ℝ)

def PrimeCharPCondition_44 : Prop := PrimeWittVectorCondition_2 → PrimeCharPCondition_22 → PrimeCharPCondition_37 → PrimeCharPCondition_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submoduleInProof_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → idealMvPowerSeries K (arithmeticInProof_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
            grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j ∈
        submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * cardInProof_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 κ ∧
          Pt j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * cardInProof_10 q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
            ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ
                IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submoduleInProof_77 s l m} ⊔
            submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 (4 * cardInProof_10 q r s l m κ : ℝ)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleInProof_143 submoduleMaxBeta submoduleMaxBeta_2 cardInProof inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeWittVectorCondition_2)

def submoduleSubfield_12 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittVectorSubfieldCarrier p) (θ : Fin n → WittVectorSubfieldCarrier p)
    (s₀ n₀ M : WittVectorSubfieldCarrier p)
    (τ : IhCases r → ℝ) : ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) :=
  submoduleSubfield_6 p (m + 1) k (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 g₀ θ) s₀ n₀ M) (inlInProof_19 r)
      (submoduleInProof_151 q s l m κ) τ
    (inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))

def MvPolynomialIsHomogeneousCondition_29 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X IhCases.polynomialMvPolynomial_4 ^ δ = aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h * Q₁ + X
          IhCases.polynomialMvPolynomial_4 ^ G * Q₂ +
        (X IhCases.inlInr_9 * X IhCases.polynomialMvPolynomial_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * Q₃

def PrimeLocalResolutionDataCondition : Prop := PrimeWittVectorCondition_2 → PrimeCharPCondition_22 → PrimeCharPCondition_37 → PrimeCharPCondition_15 → PrimeCharPCondition_44 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) h ∈ submoduleInProof_143 p (ResidueGeometry.PrimeFieldClosure p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval
            ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) ∈
      (submoduleSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleInProof_76 p (ResidueGeometry.PrimeFieldClosure p) r m k
            (mvPolynomialWittVector_4 p (ResidueGeometry.PrimeFieldClosure p) r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      submoduleDep p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) 1 ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ)

def CardPrimeCondition_9 : Prop := PrimeCharPCondition_15 → MvPolynomialIsHomogeneousCondition_29 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → cardInProof 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p)
          (X IhCases.polynomialMvPolynomial_4) ^ submoduleInProof_151 q s l m κ 1} ⊔
        submoduleInProof_76 p (ResidueGeometry.PrimeFieldClosure p) r m k
            (mvPolynomialWittVector_4 p (ResidueGeometry.PrimeFieldClosure p) r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p)
              (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h)}) *
      submoduleDep p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) 1 ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ)

def PrimeGrpOverCondition_2 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      grpOver p (arithmeticInProof_2 r m) K (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1
              (cardInProof 1 q r s l m κ : ℝ) ∧
      grpOver p (arithmeticInProof_2 r m) K (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)) ∈
        submoduleDep p (arithmeticInProof_2 r m) K τ (inlInProof_4 1 q r s l m κ (τ ∘ elimInl r) 1)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta submoduleMaxBeta_2 cardInProof submoduleMaxBeta_3 submoduleMaxBeta_5 submoduleMaxBeta_4 inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeWittVectorCondition_2)

theorem mulPosUnfold (hIso : PrimeWittVectorCondition_2) (mulPos_21 : PrimeCharPCondition_22) (mulPos_20 : PrimeCharPCondition_37) (inverseInProof_4 : PrimeCharPCondition_15)
    (hOne : PrimeCharPCondition_44) (mulPos_22 : PrimeLocalResolutionDataCondition) (leOfDvd_2 : MvPolynomialIsHomogeneousCondition_29) (stepsInProof : CardPrimeCondition_9)
    (lKCondition : PrimeGrpOverCondition_2) : PrimeIsUnitCondition := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    unfold submoduleMaxBeta_3 submoduleMaxBeta_5; positivity
  have hSB : cardInProof 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ
          (1 + 1)) := rfl
  have hr2Impl : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
      unfold submoduleMaxBeta_3 submoduleMaxBeta_5
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hC p (ResidueGeometry.PrimeFieldClosure p) θ (r ^ 2) hθ hr2Impl hκ
  refine ⟨submoduleMaxBeta q s l m + δ, ?_⟩
  have hkkImpl : 2 * (cardInProof 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := mulPos_22 hIso mulPos_21 mulPos_20 inverseInProof_4 hOne q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := stepsInProof inverseInProof_4 leOfDvd_2 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ listHeightLog hhom hδ
  obtain ⟨h2, h3⟩ := lKCondition q s l m κ r hq hr p (ResidueGeometry.PrimeFieldClosure p) δ hδ τ hτ
  have key := Arithmetic.A.arithmeticMembership (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : IhCases r => m + 1) (ResidueGeometry.PrimeFieldClosure p))
      (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))
    (U := fun j _ => grpOver p _ _ (X (inlInProof_19 r j)) ^ submoduleInProof_151 q s l m κ j)
    (F := fun j => if j = 0 then
      grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p)
              (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h)
      else grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)))
    (d := 1) le_rfl hkkImpl ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic.A.submoduleDepBound_4 (by exact_mod_cast hk) h2, h3⟩

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end
