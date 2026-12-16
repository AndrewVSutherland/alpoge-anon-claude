import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittVectorAevalIdentity (m N : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    Pt p (Fin N) (idealMvPowerSeries K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : Fin N => m + 1) (subringMvPolynomial_2 i j) * aevalIdentity p (fun _ :
      Fin N => m + 1) K j

def aevalIdentitySucc (m N : ℕ) (e : Fin N → ℕ) : Pt p (Fin N) (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) :=
  fun i => aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * aevalIdentity p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def submoduleInProof_130 (m N : ℕ) (s : ℝ) : Submodule K (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def PrimeCharPCondition_145 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (subringMvPolynomial_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleDep_2 p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N (subringMvPolynomial_2 f)) P₀ ∈
        submoduleDep_3 p (fun _ : Fin N => m + 1) K (valuationLtOne_2 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (aevalIdentitySucc p K m N e) (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity
            p K m N (subringMvPolynomial_2 f)) P₀) ∈
          submoduleInProof_130 p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def PrimeCharPCondition_110 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (subringMvPolynomial_2 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : idealMvPowerSeries K fun _ : Fin N => m + 1) (σ : ℝ), subringMvPolynomial_2.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (aevalIdentitySucc p K m N e) (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K
        m N subringMvPolynomial_2) P) ∈
      submoduleInProof_130 p K m N σ →
    ∀ I : ProjectiveVarietiesCondition fun _ : Fin N => m + 1, asIdealEqP p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (aevalIdentitySucc p K m N e)
          (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P)) ∈
        submoduleInProof_130 p K m N (σ - (m + 1) * (r₁ + 1) * c)

def PrimeCharPCondition_45 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : idealMvPowerSeries K fun _ : Fin N => m + 1) (δ c : ℝ), subringMvPolynomial_2.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) P ∈ submoduleDep_3 p (fun _ : Fin N => m + 1) K
        (valuationLtOne_2 {j}) δ) →
    ∀ I : ProjectiveVarietiesCondition fun _ : Fin N => m + 1, asIdealEqP p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P) ∈
        submoduleDep_3 p (fun _ : Fin N => m + 1) K (valuationLtOne_2 {j}) (δ - c)

end ExplicitBounds.SubspaceTheorem
