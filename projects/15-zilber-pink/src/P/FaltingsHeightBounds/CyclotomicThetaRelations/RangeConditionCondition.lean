module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def elimInProof_14 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (expInProof M τ) fun c => expInProof_2 M τ z c

def elimInProof_58 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (fun c => ε c * expInProof M τ (σ c)) fun c => ε c * expInProof_2 M τ z (σ c)

def elimInProof_45 (g M : ℕ) : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def elimInProof_49 (g M : ℕ) : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def IsWeightedHomogeneousElimCondition {R : Type} [CommSemiring R]
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (elimInProof_45 g M) d ∧
    P.IsWeightedHomogeneous (elimInProof_49 g M) e

def MatrixSiegelCondition_77 (M : ℕ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M)
    (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
    eval (elimInProof_14 M τ z) B * matrixElim M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (elimInProof_14 M τ z) A * expInProof M τ b ^ 2 *
        expInProof_2 M τ z (I none) ^ (g + 1)

def mvPolynomialInProof_322 {L : Type} [Field L] (y : CharZeroDerivationRankGermData g M → L)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L) :
    MvPolynomial (CharZeroDerivationRankGermData g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def MatrixSiegelCondition_166 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
      expInProof M τ b ≠ 0 → (∃ z, matrixElim M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
        IsWeightedHomogeneousElimCondition A d e ∧ IsWeightedHomogeneousElimCondition B d e ∧ MatrixSiegelCondition_77 M I b A B ∧
          ∃ z, eval (elimInProof_14 M τ z) B ≠ 0 ∧ matrixElim M τ z I ≠ 0

def MatrixSiegelCondition_106 (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M)
      (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
      IsWeightedHomogeneousElimCondition A d e → IsWeightedHomogeneousElimCondition B d e → MatrixSiegelCondition_77 M I b A B →
      ∀ z, eval (elimInProof_14 M τ z) B ≠ 0 → matrixElim M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ,
        (∀ m, A'.coeff m ∈ subfieldInProof_15 M) ∧ (∀ m, B'.coeff m ∈ subfieldInProof_15 M) ∧
        IsWeightedHomogeneousElimCondition A' d e ∧ IsWeightedHomogeneousElimCondition B' d e ∧ MatrixSiegelCondition_77 M I b A' B' ∧
          eval (elimInProof_14 M τ z) B' ≠ 0

def MatrixSiegelCondition_88 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
      expInProof M τ b ≠ 0 → (∃ z, matrixElim M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ subfieldInProof_15 M) ∧ (∀ m, B.coeff m ∈ subfieldInProof_15 M) ∧
        IsWeightedHomogeneousElimCondition A d e ∧ IsWeightedHomogeneousElimCondition B d e ∧ MatrixSiegelCondition_77 M I b A B ∧
          ∃ z, eval (elimInProof_14 M τ z) B ≠ 0 ∧ matrixElim M τ z I ≠ 0

def ArithmeticAbelianHeightsCondition_191 : Prop :=
  MatrixSiegelCondition_166 → (∀ g M : ℕ, MatrixSiegelCondition_106 g M) → MatrixSiegelCondition_88

def CoprimeMvPolynomialCondition_2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M)
      (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
      (∀ m, A.coeff m ∈ subfieldInProof_15 M) → (∀ m, B.coeff m ∈ subfieldInProof_15 M) →
      MatrixSiegelCondition_77 M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ' → ∀ z : Fin g → ℂ,
        eval (elimInProof_58 M τ' σ (expInProof_14 M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, expInProof_14 M k (I s)) * matrixElim M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (elimInProof_58 M τ' σ (expInProof_14 M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (expInProof_14 M k b * expInProof M τ' (σ b)) ^ 2 *
            (expInProof_14 M k (I none) * expInProof_2 M τ' z (σ (I none))) ^ (g + 1)

def DifferentiableAtMatrixCondition_2 : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def MvPolynomialMatrixCondition_16 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ),
    SiegelImpl τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, mvPolynomialEval_3 s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, mvPolynomialInProof_34 s τ' σ ε ρ (ρ P / ρ Q) z =
        mvPolynomialEval_3 s τ' σ ε P z / mvPolynomialEval_3 s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (mvPolynomialInProof_34 s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => mvPolynomialEval_3 s τ' σ ε P w / mvPolynomialEval_3 s τ' σ ε Q w) z

def ArithmeticAbelianHeightsCondition_246 : Prop := MatrixSiegelCondition → AnalyticOnNhdUnivCondition → MvPolynomialMatrixCondition_16

def MatrixSiegelCondition_37 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → SiegelImpl τ →
    ∀ c : CharZeroDerivationRankGermData g M, ∃ z, expInProof_2 M τ z c ≠ 0

def IntermediateFieldAdjoinCondition_17 : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : TopFormModel L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def MatrixSiegelCondition_128 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ →
      ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 →
      idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M) →
      ∀ I : Option (Fin g) → CharZeroDerivationRankGermData g M, (∃ z, matrixElim M τ z I ≠ 0) →
        ∃ x : Fin g → intermediateFieldInProof_4 hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def MvPolynomialIntermediateField : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : CharZeroDerivationRankGermData g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (b : CharZeroDerivationRankGermData g M)
    (A B : MvPolynomial (CharZeroDerivationRankGermData g M) L) (e : ℕ) (x : Fin g → intermediateFieldInProof_4 hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
      (∀ j, (m.coord j : intermediateFieldInProof_4 hM ρ) = x j) ∧
      ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def ArithmeticAbelianHeightsCondition_258 : Prop := IntermediateFieldAdjoinCondition_17 → MvPolynomialIntermediateField

def MvPolynomialTopFormModelCondition_3 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : CharZeroDerivationRankGermData g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (b : CharZeroDerivationRankGermData g M) (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (κ : ℂ),
    IsWeightedHomogeneousElimCondition A d e → IsWeightedHomogeneousElimCondition B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (mvPolynomialInProof_322 y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : intermediateFieldInProof_4 hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) =
      ρ (mvPolynomialInProof_322 y B) / (ρ (mvPolynomialInProof_322 y A) * algebraMap L F (y b ^ 2)) →
    SiegelImpl τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    (fun c => ε c * expInProof M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (elimInProof_58 M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * matrixElim M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (elimInProof_58 M τ' σ ε z) (A.map s) *
          (ε b * expInProof M τ' (σ b)) ^ 2 *
          (ε (I none) * expInProof_2 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def ArithmeticAbelianHeightsCondition_263 : Prop := MvPolynomialMatrixCondition_16 → DifferentiableAtMatrixCondition_2 → MatrixSiegelCondition → MvPolynomialTopFormModelCondition_3

def RangeCondition_15 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = expInProof_17 M 1 →
    ∀ x ∈ subfieldInProof_15 M, x ∈ i.range

def RangeConditionCondition_5 : Prop :=
  MatrixSiegelCondition_88 → (∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_2 g M hM) →
    MvPolynomialIntermediateField → MvPolynomialTopFormModelCondition_3 → MatrixSiegelCondition_128 → ArithmeticAbelianHeightsCondition_17 →
    MatrixSiegelCondition_37 → RangeCondition_15 → IsPrimitiveRootExpCondition → NumberFieldCondition_17 →
    MatrixSiegelCondition_59 → MatrixSiegelCondition_2 → ExpModLtCondition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_23 g M hM

end Arithmetic.AbelianHeights
