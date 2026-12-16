module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def subfieldInProof_15 (M : ℕ) : Subfield ℂ :=
  Subfield.closure {expInProof_17 M 1}

def mvPolynomialInProof_207 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ →ₐ[ℂ]
      MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def elimInProof_47 (φ : ℂ ≃+* ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (fun c => φ (expInProof M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (expInProof_2 M τ z (σ.symm c)) / ε (σ.symm c))

def SubmoduleSpanCondition_29 (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ idealMvPolynomial_10 g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ |
      Q ∈ idealMvPolynomial_10 g M ∧ ∀ m, Q.coeff m ∈ subfieldInProof_15 M}

def CoprimeMvPolynomialCondition_3 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ,
      (∀ m, P.coeff m ∈ subfieldInProof_15 M) →
      (P ∈ idealMvPolynomial_10 g M ↔
        mvPolynomialInProof_207 σ (expInProof_14 M k) (P.map (φ : ℂ →+* ℂ)) ∈ idealMvPolynomial_10 g M)

def SubfieldCondition_3 : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ subfieldInProof_15 M → ψ x ∈ subfieldInProof_15 M) ∧
      ∀ (k : ℕ) (c : CharZeroDerivationRankGermData g M), expInProof_14 M k c ∈ subfieldInProof_15 M

def CoprimeMatrixCondition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ idealMvPolynomial_10 g M, eval (elimInProof_47 φ σ (expInProof_14 M k) τ z) P = 0

def SubfieldConditionCondition : Prop :=
  SubfieldCondition_3 → ∀ (g M : ℕ) (hM : 0 < M), SubmoduleSpanCondition_29 g M →
    CoprimeMvPolynomialCondition_3 g M hM → CoprimeMatrixCondition g M hM

def CoprimeToEmbeddingCondition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T → BijOnCondition M (T.map σ.toEmbedding)

def MatrixSiegelCondition_39 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ₁ → SiegelImpl τ₂ → ExpCondition_9 M τ₁ τ₂ →
      ∀ z, ∃ z', ExpCondition_8 M τ₁ τ₂ z z'

def CoprimeMatrixCondition_4 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), SiegelImpl τ' ∧
        (fun c => expInProof_14 M k c * expInProof M τ' (σ c)) = κ • (φ ∘ expInProof M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (expInProof_2 M τ z c)) =
            r • fun c => expInProof_14 M k c * expInProof_2 M τ' z' (σ c)

def ArithmeticAbelianHeightsCondition_163 : Prop :=
  ZeroLocusEvalCondition → MatrixSiegelCondition_2 → CoprimeToEmbeddingCondition → MatrixSiegelCondition_12 →
    MatrixSiegelCondition_39 → ExpModLtCondition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      CoprimeMatrixCondition g M hM → CoprimeMatrixCondition_4 g M hM

def MatrixSiegelCondition_140 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), 1 ≤ g → 0 < M → SiegelImpl τ →
    ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      (∀ z, eval (fun c => ε c * expInProof_2 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * expInProof_2 M τ z (σ c)) P = 0

def IdealMvPolynomialCondition_51 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def ArithmeticAbelianHeightsCondition_100 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), CoprimeExpCondition 0 M hM

def ArithmeticAbelianHeightsCondition_101 : Prop :=
  MatrixSiegelCondition_140 → MatrixSiegelCondition_19 → MatrixSiegelCondition_24 → IdealMvPolynomialCondition_29 →
    IdealMvPolynomialCondition_51 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      CoprimeMatrixCondition_4 g M hM → CoprimeExpCondition g M hM

def ArithmeticAbelianHeightsCondition_38 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → CoprimeExpCondition g M hM

end Arithmetic.AbelianHeights
