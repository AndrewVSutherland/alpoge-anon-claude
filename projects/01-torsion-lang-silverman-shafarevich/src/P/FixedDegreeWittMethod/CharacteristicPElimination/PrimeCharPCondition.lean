module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

def wittVector_15 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjectiveVarietiesCondition dep) : ℕ := Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) I

def depInProof_30 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjectiveVarietiesCondition dep) :=
  (depBound_4 (p := p) (dep := dep) b).toFinset

def depInProof_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjectiveVarietiesCondition dep) :=
  (depInProof_30 p dep t).filter fun I => asIdealEqP p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def supportCoeff_11 {ζ : Type} (k : ℕ) (R : MatrixCoeffCarrier K n ζ) : MatrixCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalIdentity p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - depInProof_2 p a)) *
    ev K _ (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def submoduleInProof_193 {ι : Type} (T : MatrixCoeffCarrier K n ι →ₗ[K] MatrixCoeffCarrier K n ι) (θ a : ℕ) (P : MatrixCoeffCarrier K n ι) : Submodule K (MatrixCoeffCarrier K n ι) :=
  Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition fun _ : ι => n, asIdealEqP p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure PullInlDenDepData (T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = aevalIdentityInl p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDep p _ K τ γ →
    T A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  maximalIdealIdentity : ∀ (b : ℕ) A, θ ≤ b → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
    aevalIdentityInl p K n (β := β) den ^ (n * (b - θ)) * T A ∈ maximalIdealIdentity p K n θ b (rel p K n den num) * submoduleDep p _ K 1 (b + n * c * b : ℕ)
end

def arithmeticSubmoduleMatrix_29 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def arithmeticSubmoduleMatrix_14 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def arithmeticSubmoduleMatrix_6 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def arithmeticSubmoduleMatrix_17 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def arithmeticSubmoduleMatrix_16 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def arithmeticSubmoduleMatrix_13 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def PrimeCharPCondition_46 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q

end Arithmetic.WittVectorMethod.CharPElimination
