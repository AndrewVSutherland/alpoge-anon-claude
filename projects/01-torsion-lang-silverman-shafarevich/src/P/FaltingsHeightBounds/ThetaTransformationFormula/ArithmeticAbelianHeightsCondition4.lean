module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def matrixInProof_141 (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def dualInProof_14 {M : ℕ} (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def evalDual_2 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  eval (dualInProof_14 c n) P * exp (Real.pi * I * (dualInProof_14 c n ⬝ᵥ τ *ᵥ dualInProof_14 c n) +
    2 * Real.pi * I * (dualInProof_14 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def evalDual (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) : ℂ :=
  ∑' n : Fin g → ℤ, evalDual_2 M P τ c n

def mvPolynomialInProof_172 (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def MatrixMatrixCondition_6 (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ matrixInProof_141 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def MvPolynomialMatrixCondition_4 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ matrixInProof_141 g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ), ‖evalDual_2 M P τ c n‖ ≤ b n

def MvPolynomialEvalDualCondition : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M),
    MatrixMatrixCondition_6 (fun τ => evalDual M P τ c) ∧
    ContinuousOn (fun τ => evalDual M P τ c) (matrixInProof_141 g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => evalDual M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ matrixInProof_141 g} ∧
    ∀ τ ∈ matrixInProof_141 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => evalDual M P (τ + t • D) c)
        (evalDual M (P * mvPolynomialInProof_172 D) τ c) 0

def MatrixExpCondition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M),
    expInProof M τ c = evalDual M 1 τ c ∧
      (τ ∈ matrixInProof_141 g → ∀ p : arithmeticAbelianHeights g,
        derivExp M τ c p = evalDual M (X p.1.1 * X p.1.2) τ c)

def MatrixContinuousOnCondition : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g)) →
    ∀ P : MvPolynomial σ ℂ, MatrixMatrixCondition_6 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixInProof_141 g)

def ExpContinuousOnCondition : Prop :=
  ∀ g M : ℕ, (∀ c : CharZeroDerivationRankGermData g M, MatrixMatrixCondition_6 (fun τ => expInProof M τ c) ∧
      ContinuousOn (fun τ => expInProof M τ c) (matrixInProof_141 g)) ∧
    ∀ f : Frame g M, MatrixMatrixCondition_6 (fun τ => genFinsuppMembership M τ f) ∧
      ContinuousOn (fun τ => genFinsuppMembership M τ f) (matrixInProof_141 g)

def MatrixSiegelCondition_76 : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), MatrixMatrixCondition_6 F →
    ∀ τ₀, SiegelImpl τ₀ → (∀ᶠ τ in 𝓝[{τ | SiegelImpl τ}] τ₀, F τ = 0) → ∀ τ, SiegelImpl τ → F τ = 0

def MatrixConvexCondition : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), MatrixMatrixCondition_6 F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ SiegelImpl τ ∧ F τ ≠ 0}

def MatrixContinuousOnCondition_2 : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, SiegelImpl τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, SiegelImpl τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | SiegelImpl τ} ∧
        ∀ τ, SiegelImpl τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def ArithmeticAbelianHeightsCondition_284 : Prop := MvPolynomialMatrixCondition_4 → MvPolynomialEvalDualCondition

def ArithmeticAbelianHeightsCondition_344 : Prop := MvPolynomialEvalDualCondition → MatrixExpCondition

def ArithmeticAbelianHeightsCondition_267 : Prop :=
  MvPolynomialEvalDualCondition → MatrixExpCondition → MatrixContinuousOnCondition → ExpContinuousOnCondition

def ArithmeticAbelianHeightsCondition_283 : Prop :=
  MatrixContinuousOnCondition → MatrixSiegelCondition_76 → MatrixConvexCondition →
    MatrixContinuousOnCondition_2

end Arithmetic.AbelianHeights
