module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeWittVectorCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))),
    P ∈ submoduleInProof_78 p K m θ r l T s → 2 * (m + 1) * asIdealEqP p 1 I ≤ T → D p K I P ∈ submoduleInProof_78 p K m θ r l T (s + 1)

def PrimeWittVectorCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))), P ∈ submoduleInProof_78 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : idealMvPowerSeries K (depInProof 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submoduleInProof_78 p K m θ r l T s ∧ P₁ ∈ submoduleDep_2 p _ K 1 γ

def FactorialCondition : Prop :=
  ∀ q s m l κ : ℕ, PrimeInfiniteCondition q s m l → PrimeCharPCondition_31 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    PrimeInfiniteCondition_2 q (s + 1) l m κ

end Arithmetic.BinaryForms.MonicCondition
