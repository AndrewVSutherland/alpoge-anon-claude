module
public import P.ThetaIntegralModels.ThetaConstants.MvPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial

def MatrixSiegelCondition_120 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' → ExpCondition_9 M τ τ' →
    ∃ γ, SymplecticGroupSiegelCondition M γ ∧ τ' = matrixInProof_64 γ τ

def MatrixSiegelCondition_175 (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    SymplecticGroupSiegelCondition M γ → SiegelImpl τ → matrixInProof_64 γ τ = τ → γ = 1 ∨ γ = -1

def SmoothLocalizationCondition (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, ArithmeticAbelianHeightsCondition_197 s ∧ mvPolynomialInProof_444 (g := g) M s ∉ idealMvPolynomial_15 g M) ∧
    ∀ s, ArithmeticAbelianHeightsCondition_197 s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (idealMvPolynomial_15 g M) (mvPolynomialInProof_444 M s)))

def HaveINeZeroCondition : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    MatrixSiegelCondition_120 g M ∧ MatrixSiegelCondition_175 g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; SmoothLocalizationCondition g M)

def MatrixSymplecticGroupCondition_8 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → SiegelImpl τ →
      (matrixInProof_87 γ τ).det ≠ 0 ∧ SiegelImpl (matrixInProof_64 γ τ)

def MatrixSymplecticGroupCondition_9 : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → SiegelImpl τ →
      matrixInProof_64 (γ * δ) τ = matrixInProof_64 γ (matrixInProof_64 δ τ) ∧
        matrixInProof_64 (-γ) τ = matrixInProof_64 γ τ

def MatrixSymplecticGroupCondition_10 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → SiegelImpl τ → matrixInProof_64 γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def MatrixCondition_36 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → ArithmeticAbelianHeightsCondition_3 n γ → γ = 1

def MatrixCondition_47 (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, SymplecticGroupSiegelCondition M γ →
    ArithmeticAbelianHeightsCondition_3 3 γ ∨ ArithmeticAbelianHeightsCondition_3 3 (-γ)

def MatrixIsSymmCondition_8 : Prop :=
  ∀ (g M : ℕ) (c : CharZeroDerivationRankGermData g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => expInProof M (τ + t • Δ) c) {t | SiegelImpl (τ + t • Δ)}

def IsPrimeCondition_5 : Prop :=
  ∀ g M : ℕ, (idealMvPolynomial_15 g M).IsPrime

def ArithmeticAbelianHeightsCondition_104 : Prop :=
  MatrixIsSymmCondition_8 → IsPrimeCondition_5

def IsDomainIsIntegrallyClosedCondition_4 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def IsDomainIsIntegrallyClosedCondition_5 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def ArithmeticAbelianHeightsCondition_276 : Prop :=
  IsDomainIsIntegrallyClosedCondition_4 → IsDomainIsIntegrallyClosedCondition_5

end Arithmetic.AbelianHeights

