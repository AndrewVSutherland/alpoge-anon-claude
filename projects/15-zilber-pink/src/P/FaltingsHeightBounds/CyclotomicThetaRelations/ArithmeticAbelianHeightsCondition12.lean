module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev ArithmeticAbelianHeightsCarrier_2 (g M : ℕ) : Type :=
  (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ⊕ (CharZeroDerivationRankGermData g M × Fin g)

def fderivSingle (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => expInProof_2 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def elimFderivSingle (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ArithmeticAbelianHeightsCarrier_2 g M → ℂ :=
  Sum.elim (elimInProof_14 M τ z) fun p => fderivSingle M τ z p.1 p.2

def elimFderivSingle_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (z : Fin g → ℂ) :
    ArithmeticAbelianHeightsCarrier_2 g M → ℂ :=
  Sum.elim (elimInProof_58 M τ σ ε z) fun p => ε p.1 * fderivSingle M τ z (σ p.1) p.2

def CoprimeExpCondition_5 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ Q : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z, eval (elimFderivSingle M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ' → ∀ z : Fin g → ℂ,
        eval (elimFderivSingle_2 M τ' σ (expInProof_14 M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def ArithmeticAbelianHeightsCondition_229 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), CoprimeExpCondition_5 g M hM → CoprimeMvPolynomialCondition_2 g M hM

def elimInProof_68 : ArithmeticAbelianHeightsCarrier_2 g M → CharZeroDerivationRankGermData g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def elimInProof_76 : ArithmeticAbelianHeightsCarrier_2 g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev ArithmeticAbelianHeightsCarrier_3 (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) : Type :=
  Σ x : ArithmeticAbelianHeightsCarrier_2 g M, Fin (m x)

def elimInProof_85 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier_3 m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M

def matrixInProof_396 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => elimInProof_85 n s j * elimInProof_85 n s k

def elimInProof_65 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if elimInProof_76 s.1 then elimInProof_85 n s else 0

def elimInProof_92 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : CharZeroDerivationRankGermData g M × Fin g => elimInProof_85 n s p.2) s.1

def expElim_2 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, elimInProof_85 n s j * (((elimInProof_68 s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixElim_6 (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ // matrixInProof_396 n = A ∧ elimInProof_65 n = v},
    (elimInProof_92 n.1 : ℂ) * expElim_2 n.1

def supportCoeff_10 (Q : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * matrixElim_6 m A v

def MvPolynomialMatrixCondition_3 (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), SiegelImpl τ →
    Summable (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z‖) ∧
      HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z)
        (eval (elimFderivSingle M τ z) Q)

def MatrixMatrixElimCondition (g M : ℕ) : Prop :=
  0 < M → ∀ (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    matrixElim_6 m A v ∈ subfieldInProof_15 M ∧
      (matrixElim_6 m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def CoprimeExpCondition_3 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ (Q : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), SiegelImpl τ' →
      HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ' z)
        (eval (elimFderivSingle_2 M τ' σ (expInProof_14 M k) z) (Q.map (φ : ℂ →+* ℂ)))

def ArithmeticAbelianHeightsCondition_327 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), MvPolynomialMatrixCondition_3 g M → MatrixMatrixElimCondition g M →
    MatrixIsSymmCondition_3 g → CoprimeExpCondition_3 g M hM → CoprimeExpCondition_5 g M hM

end Arithmetic.AbelianHeights
