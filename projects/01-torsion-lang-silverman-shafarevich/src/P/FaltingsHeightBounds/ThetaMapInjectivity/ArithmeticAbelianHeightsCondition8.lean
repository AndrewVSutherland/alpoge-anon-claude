module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField

def MatrixSiegelCondition_152 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      SymplecticGroupSiegelCondition M γ → SiegelImpl τ →
        idealMvPolynomial_3 ℂ (RingHom.id ℂ) (matrixInProof_64 γ τ) M = idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M

def NumberFieldRangeCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def NumberFieldIdealCondition_23 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def ArithmeticAbelianHeightsCondition_245 : Prop :=
  NumberFieldRangeCondition → NumberFieldIdealCondition_23

def MatrixSiegelCondition_190 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → expInProof M τ ≠ 0

def ArithmeticAbelianHeightsCondition_307 : Prop :=
  MatrixSiegelCondition_41 → MatrixSiegelCondition_190

def ArithmeticAbelianHeightsCondition_335 : Prop :=
  MatrixSiegelCondition_190 →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → CoprimeExpCondition g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → MatrixSiegelCondition_120 g M) →
    MatrixSiegelCondition_152 → NumberFieldIdealCondition_23 → ArithmeticAbelianHeightsCondition_17

end Arithmetic.AbelianHeights
