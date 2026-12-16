module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def expInProof_9 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : CharZeroDerivationRankGermData g N → ℂ :=
  fun c => expInProof_2 N τ z c

def toAffinePoint_3 (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def elimCexp (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • toAffinePoint_3 τ p q

def ExpCondition_8 (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ expInProof_9 N τ' z' = κ • expInProof_9 N τ z

def ArithmeticAbelianHeightsCondition_10 (M N : ℕ) (c c' : CharZeroDerivationRankGermData g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def MatrixIsSymmCondition : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : CharZeroDerivationRankGermData g N), τ.IsSymm →
    expInProof_2 N τ (z + toAffinePoint_3 τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        expInProof_2 N τ z c

def MatrixIsSymmCondition_2 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → ExpCondition_9 M τ τ' →
      ExpCondition_8 N τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)

def MatrixSiegelCondition_12 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → SiegelImpl τ →
    expInProof_9 N τ z ≠ 0

def MatrixSiegelCondition_17 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → SiegelImpl τ →
    ExpCondition_8 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • toAffinePoint_3 τ p q

def MatrixSiegelCondition_114 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → SiegelImpl τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (expInProof_9 N τ z) fun j c =>
        fderiv ℂ (fun w => expInProof_2 N τ w c) z (Pi.single j 1)

def MatrixSiegelCondition_3 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → SiegelImpl τ →
    expInProof_9 N τ z ≠ 0

def MatrixSiegelCondition_7 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → SiegelImpl τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (expInProof_9 N τ z) fun j c =>
        fderiv ℂ (fun w => expInProof_2 N τ w c) z (Pi.single j 1)

def MatrixMvPolynomialCondition_13 : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ), SiegelImpl τ →
      G.IsHomogeneous k → (∀ p q, eval (expInProof_9 N τ (elimCexp τ m p q)) G = 0) →
        ∀ z, eval (expInProof_9 N τ z) G = 0

def MatrixMvPolynomialCondition_36 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ), SiegelImpl τ →
      G.IsHomogeneous k → (∀ p q, eval (expInProof_9 N τ (elimCexp τ m p q)) G = 0) →
        ∀ z, eval (expInProof_9 N τ z) G = 0

def MatrixSiegelCondition_97 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ y : CharZeroDerivationRankGermData g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (expInProof_9 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • expInProof_9 N τ z

def MatrixSiegelCondition_67 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' →
      (∀ p q, ExpCondition_8 N τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)) →
        ∀ z, ∃ z', ExpCondition_8 N τ τ' z z'

def ArithmeticAbelianHeightsCondition_131 : Prop :=
  MatrixMvPolynomialCondition_36 → MatrixSiegelCondition_12 → MatrixSiegelCondition_97 → MatrixSiegelCondition_67

def MatrixSiegelCondition_48 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ∃ z', ExpCondition_8 N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, ExpCondition_8 N τ τ' z (F z)

def ArithmeticAbelianHeightsCondition_313 : Prop :=
  MatrixSiegelCondition_17 → MatrixSiegelCondition_114 → MatrixSiegelCondition_12 → MatrixSiegelCondition_48

def MatrixSiegelCondition_52 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    SiegelImpl τ → SiegelImpl τ' → Continuous F → (∀ z, ExpCondition_8 N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • toAffinePoint_3 τ p q) = F z + μ

def ArithmeticAbelianHeightsCondition_173 : Prop :=
  MatrixIsSymmCondition → MatrixSiegelCondition_17 → MatrixSiegelCondition_52

def MatrixSiegelCondition_32 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → SiegelImpl τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • toAffinePoint_3 τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def MatrixSiegelCondition_36 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ExpCondition_8 N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ elimCexp τ M p q + b = elimCexp τ' M p q + (N : ℂ) • toAffinePoint_3 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      ArithmeticAbelianHeightsCondition_3 (M * N) γ ∧ τ' = matrixInProof_64 γ τ

def MatrixSymplecticGroupCondition_17 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
        ∀ τ, SiegelImpl τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, expInProof M (matrixInProof_64 γ τ) c = κ * ε c * expInProof M τ c

def MatrixSiegelCondition_41 : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M), 2 ≤ N → 0 < M →
    N ∣ M → SiegelImpl τ → ∃ c', ArithmeticAbelianHeightsCondition_10 M N c c' ∧ expInProof M τ c' ≠ 0

def ArithmeticAbelianHeightsCondition_180 : Prop :=
  MatrixSiegelCondition_12 → MatrixSiegelCondition_41

end Arithmetic.AbelianHeights
