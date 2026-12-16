module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField

variable {g M : ℕ}

def expInProof_17 (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def modLt (hM : 0 < M) (k : ℕ) (c : CharZeroDerivationRankGermData g M) : CharZeroDerivationRankGermData g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def expInProof_14 (M k : ℕ) (c : CharZeroDerivationRankGermData g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def MatrixSiegelCondition_195 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = expInProof_17 M 1 → s ζ = expInProof_17 M k) →
          ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), SiegelImpl τ' ∧
            RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ (expInProof_14 M k) ∧
            (fun c => expInProof_14 M k c * expInProof M τ' (σ c)) = κ • (s ∘ y)

def MatrixSiegelCondition_23 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
        ∃ m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = expInProof_17 M 1 → s ζ = expInProof_17 M k) →
            ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), SiegelImpl τ' →
              RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ (expInProof_14 M k) →
              (fun c => expInProof_14 M k c * expInProof M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, mvPolynomialCoeff hM m₀ s τ' σ (expInProof_14 M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def MatrixSiegelCondition_61 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) (κ : ℂ),
      expInProof M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          (∀ᵐ z, mvPolynomialCoeff hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          NumberFieldIntermediateField_4 hM ρ y m₀ N₁

def ArithmeticAbelianHeightsCondition_460 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    MatrixSiegelCondition_195 g M hM ∧ MatrixSiegelCondition_23 g M hM ∧ MatrixSiegelCondition_61 g M hM N₁

def ArithmeticAbelianHeightsCondition_21 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    MatrixSiegelCondition_86 g M hM N₁

def IsPrimitiveRootExpCondition : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = expInProof_17 M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = expInProof_17 M 1 → s ζ = expInProof_17 M k

def CoprimeModLtCondition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, ∀ c, σ c = modLt hM k c

def ExpModLtCondition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : CharZeroDerivationRankGermData g M, ‖expInProof_14 M k c‖ = 1) ∧
      (∀ c : CharZeroDerivationRankGermData g M, modLt hM 1 c = c) ∧
      (∀ c : CharZeroDerivationRankGermData g M, expInProof_14 M 1 c = 1)

def MatrixEquivCondition_3 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    idealMvPolynomial_7 L i τ M (Equiv.refl _) (fun _ => 1) = idealMvPolynomial_3 L i τ M

def ArithmeticAbelianHeightsCondition_135 : Prop :=
  IsPrimitiveRootExpCondition → CoprimeModLtCondition → ExpModLtCondition → MatrixEquivCondition_3 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), MatrixSiegelCondition_195 g M hM → MatrixSiegelCondition_23 g M hM →
      MatrixSiegelCondition_61 g M hM N₁ → MatrixSiegelCondition_86 g M hM N₁

def NumberFieldCondition_17 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def CoprimeExpCondition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), SiegelImpl τ' ∧
        (fun c => expInProof_14 M k c * expInProof M τ' (σ c)) = κ • (φ ∘ expInProof M τ) ∧
        ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
          (∀ z, eval (fun c => expInProof_2 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => expInProof_14 M k c * expInProof_2 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def ArithmeticAbelianHeightsCondition_139 : Prop :=
  IsPrimitiveRootExpCondition → NumberFieldCondition_17 →
    ∀ (g M : ℕ) (hM : 0 < M), CoprimeExpCondition g M hM → MatrixSiegelCondition_195 g M hM

end Arithmetic.AbelianHeights
