module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

def DerivationCoordCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = mvPolynomialWittVector p K (aevalIdentity p (fun _ : α ⊕ β => n) K) (F l)

def PrimeCharPCondition_87 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β))
  (k θ a : ℕ) (P : MatrixCoeffCarrier K n (α ⊕ β)), PullInlDenDepData p K n den num T k θ → P ∈ submoduleDep p _ K 1 k →
  (∀ k' : ℕ, arithmeticSubmoduleMatrix_13 n k θ a ≤ k' → submoduleInProof_193 p K n T θ a P ≤ submoduleDep p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ submoduleDep p _ K τ γ →
    submoduleInProof_193 p K n T θ a P ≤ submoduleDep p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def PrimeCharPCondition_91 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β)) (P R : MatrixCoeffCarrier K n (α ⊕ β)) (u₀ : α),
  DerivationCoordCondition → BallEtaleSizedIteratesData → Arithmetic.WittVectorMethod.IntegerPointTransfer.PrimeCharPCondition_35 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → aevalIdentityInl p K n (β := β) den ≠ 0 → PullInlDenDepData p K n den num T k θ →
  P ∈ submoduleDep p _ K 1 k → R ∈ submoduleDep p _ K 1 k → EvalCondition p K n den num (P - aevalIdentityInl_2 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, arithmeticSubmoduleMatrix_14 n k θ a ≤ E → arithmeticSubmoduleMatrix_6 n k θ a + k * E ≤ k' →
  ∀ X ∈ submoduleInProof_193 p K n T θ a P, ∃ B ∈ submoduleDep p _ K 1 k', aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B ∈ submoduleDep p _ K 1 k' ∧
    aevalIdentityInl p K n (β := β) den ^ E * (X - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B) ∈
      submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k'

def PrimeCharPCondition_107 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β)) (P : MatrixCoeffCarrier K n (α ⊕ β)) (Q : MatrixCoeffCarrier K n σ) (γ : ℝ)
  (A : MatrixCoeffCarrier K n α) (j : ℕ), DerivationCoordCondition → BallEtaleSizedIteratesData → Arithmetic.WittVectorMethod.IntegerPointTransfer.PrimeCharPCondition_35 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → aevalIdentityInl p K n (β := β) den ≠ 0 →
  PullInlDenDepData p K n den num T k θ → P ∈ submoduleDep p _ K 1 k → j ≤ k → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ k → A ∈ submoduleDep p _ K 1 k →
  EvalCondition p K n den num (aevalIdentityInl p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, arithmeticSubmoduleMatrix_17 n k θ a ≤ E → arithmeticSubmoduleMatrix_16 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : ProjectiveVarietiesCondition fun _ : σ => n, asIdealEqP p 1 I ≤ (θ : ℝ) - 1 →
    aevalIdentityInl p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (submoduleInProof_193 p K n T θ a P ⊔ submoduleInProof_15 p K n k₂ (rel p K n den num)) * submoduleDep p _ K 1 k₁

def PrimeCharPCondition_100 : Prop := ∀ s n k θ a κ : ℕ, PrimeCharPCondition_46 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (MatrixCoeffCarrier K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : MatrixCoeffCarrier K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → InjectiveSubmoduleDepCondition p K n →
  Q ≠ 0 → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : ProjectiveVarietiesCondition fun _ : σ => n, asIdealEqP p 1 I ≤ (θ : ℝ) - 1 →
    aevalIdentityInl p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * submoduleDep p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aevalIdentityInl p K n (β := β) den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * submoduleDep p _ K 1 k₂

end Arithmetic.WittVectorMethod.CharPElimination
