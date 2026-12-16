module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.HdescHtwist
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

def MatrixSiegelCondition_49 : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ y : CharZeroDerivationRankGermData g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CharZeroDerivationRankGermData g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (expInProof_9 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • expInProof_9 2 τ z

def MatrixSiegelCondition_145 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' →
      (∀ p q, ExpCondition_8 2 τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)) →
        ∀ z, ∃ z', ExpCondition_8 2 τ τ' z z'

def ArithmeticAbelianHeightsCondition_58 : Prop :=
  MatrixMvPolynomialCondition_13 → MatrixSiegelCondition_3 → MatrixSiegelCondition_49 → MatrixSiegelCondition_145

def MatrixSiegelCondition_13 : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ∃ z', ExpCondition_8 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)

def MatrixSiegelCondition_109 : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        expInProof_9 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • expInProof_9 2 τ z

def ArithmeticAbelianHeightsCondition_84 : Prop :=
  MatrixSiegelCondition_122 → MatrixSiegelCondition_3 → MatrixSiegelCondition_9 →
    MatrixIsSymmCondition → MatrixSiegelCondition_99 → MatrixSiegelCondition_109

def MatrixSiegelCondition_51 : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ elimCexp τ M p q + b = elimCexp τ' M p q + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ

def ArithmeticAbelianHeightsCondition_87 : Prop :=
  MatrixIsSymmCondition → MatrixSiegelCondition_3 → MatrixSiegelCondition_109 →
    MatrixSiegelCondition_51

def MatrixSiegelCondition_80 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M), 0 < M → 2 ∣ M →
    SiegelImpl τ → ∃ c', ArithmeticAbelianHeightsCondition_10 M 2 c c' ∧ expInProof M τ c' ≠ 0

def ArithmeticAbelianHeightsCondition_64 : Prop :=
  MatrixSiegelCondition_3 → MatrixSiegelCondition_80

def MatrixSiegelCondition_103 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' → ExpCondition_9 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ

def ArithmeticAbelianHeightsCondition_66 : Prop :=
  MatrixIsSymmCondition_2 → MatrixSiegelCondition_145 → MatrixSiegelCondition_13 →
    MatrixSiegelCondition_9 → MatrixSiegelCondition_51 → MatrixSiegelCondition_103

def ArithmeticAbelianHeightsCondition_76 : Prop :=
  MatrixSiegelCondition_103 → MatrixSymplecticGroupCondition_5 → MatrixSiegelCondition_80 →
    MatrixSiegelCondition_39

def ArithmeticAbelianHeightsCondition_77 : Prop :=
  MatrixSiegelCondition_103 → MatrixSymplecticGroupCondition_5 → MatrixSiegelCondition_80 →
    MatrixSiegelCondition_3 → MatrixSiegelCondition_18 → MatrixSymplecticGroupCondition_11 →
      MatrixSiegelCondition_44

def ArithmeticAbelianHeightsCondition_52 : Prop :=
  MatrixSiegelCondition_103 → MatrixSiegelCondition_18 → MatrixSymplecticGroupCondition_16 →
    MatrixSiegelCondition_80 → MatrixSiegelCondition_142

def ArithmeticAbelianHeightsCondition_57 : Prop :=
  MatrixSiegelCondition_18 → MatrixSiegelCondition_3 → MatrixSymplecticGroupCondition_2

def ArithmeticAbelianHeightsCondition_86 : Prop :=
  ZeroLocusEvalCondition → MatrixSiegelCondition_2 → CoprimeToEmbeddingCondition → MatrixSiegelCondition_3 →
    MatrixSiegelCondition_39 → ExpModLtCondition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      CoprimeMatrixCondition g M hM → CoprimeMatrixCondition_4 g M hM

def ArithmeticAbelianHeightsCondition_31 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → PolynomialMvPolynomialCondition_10 g M

end Arithmetic.AbelianHeights
