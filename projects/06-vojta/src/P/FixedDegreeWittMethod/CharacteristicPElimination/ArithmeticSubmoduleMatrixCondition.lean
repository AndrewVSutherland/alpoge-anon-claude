module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PosBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

def PrimeCharPCondition_48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  rowInProof n (D * wittVector_15 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def PrimeCharPCondition_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatrixCoeffCarrier K n ι)),
  (∀ j < n, D.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittVector_15 n D).coeff j ∈ submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittVector_15 n D).coeff j ∈ submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (wittVector_30 p K n (β := β) den).coeff j ∈ submoduleDep p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ submoduleDep p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : Pt p κ (MatrixCoeffCarrier K n ι)) (i : κ)
  (Z : WittVector p (MatrixCoeffCarrier K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submoduleInProof_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_196 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (mvPolynomialInProof_89 p K n den num (.inr l)).coeff j ∈
      submoduleInProof_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * submoduleDep p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def ArithmeticSubmoduleMatrixCondition_20 : Prop := PrimeCharPCondition_51 → PrimeCharPCondition_16 → PrimeCharPCondition_77 → PrimeCharPCondition_196

def PrimeCharPCondition_191 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : MatrixCoeffCarrier K n (α ⊕ β)),
  0 < n → aevalIdentityInl p K n (β := β) den ≠ 0 → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
  ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - depInProof_2 p I)) * ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) = 0

def ArithmeticSubmoduleMatrixCondition_10 : Prop := PrimeCharPCondition_48 → PrimeCharPCondition_191

def PrimeCharPCondition_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : MatrixCoeffCarrier K n α) (A : MatrixCoeffCarrier K n (α ⊕ β)),
  posBound p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * posBound p K n den num t A

def PrimeCharPCondition_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  posBound p K n den num t 1 = aevalIdentityInl p K n (β := β) den ^ (n * t)

def PrimeCharPCondition_129 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatrixCoeffCarrier K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDep p _ K τ γ →
    posBound p K n den num t A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def ArithmeticSubmoduleMatrixCondition_6 : Prop := PrimeCharPCondition_51 → PrimeCharPCondition_16 → PrimeCharPCondition_129

def PrimeCharPCondition_166 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aevalIdentityInl p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatrixCoeffCarrier K n (α ⊕ β)), t ≤ b → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
    aevalIdentityInl p K n (β := β) den ^ (n * (b - t)) * posBound p K n den num t A ∈
      maximalIdealIdentity p K n t b (rel p K n den num) * submoduleDep p _ K 1 (b + n * c * b : ℕ)

def ArithmeticSubmoduleMatrixCondition_13 : Prop := PrimeCharPCondition_191 → PrimeCharPCondition_196 → PrimeCharPCondition_16 → PrimeCharPCondition_166

end Arithmetic.WittVectorMethod.CharPElimination
