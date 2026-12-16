module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

def MvPolynomialFrameCondition_4 : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((arithmeticAbelianHeights g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : arithmeticAbelianHeights g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
        HasSum (fun T : arithmeticAbelianHeights g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (frameInProof_23 M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, SiegelImpl τ → aeval (frameInProof_23 M τ) G = 0) → Φ G = 0

def MvPolynomialFrameCondition_9 : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
    (∀ τ, SiegelImpl τ → aeval (frameInProof_23 M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, SiegelImpl τ → aeval (frameInProof_23 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def MvPolynomialFrameCondition : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (frameInProof_22 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} =>
        aeval (frameInProof_23 M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def MvPolynomialFrameCondition_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
      (∃ τ, SiegelImpl τ ∧ eval (frameInProof_23 M τ) h ≠ 0) ∧
      ∀ x : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
          (∀ τ, SiegelImpl τ → eval (frameInProof_23 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, SiegelImpl τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * expInProof M τ c)
            (fun f => s ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f)

namespace WeightedHomogeneousComponentHasSumTheory

variable {g M : ℕ} {ε : Type}

def idealMvPolynomial_25 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}) => F s τ.1)

def frameMatrix_2 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => expInProof M τ c) (Sum.elim (fun f τ => genFinsuppMembership M τ f) E)

def frameInProof_49 (g M : ℕ) (heightOneSpectrum_37 : ε → ℕ) : CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => arithmeticAbelianHeights_2 g) heightOneSpectrum_37)

abbrev idealMvPolynomial_3 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  idealMvPolynomial_25 (frameMatrix_2 M E)

abbrev MvPolynomialFrameCarrier (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ idealMvPolynomial_3 M E

def MatrixSiegelCondition (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (heightOneSpectrum_37 : ε → ℕ) : Prop :=
  ∃ _ : (idealMvPolynomial_3 M E).IsPrime,
    (∀ P ∈ idealMvPolynomial_3 M E, ∀ m,
      weightedHomogeneousComponent (frameInProof_49 g M heightOneSpectrum_37) m P ∈ idealMvPolynomial_3 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ idealMvPolynomial_3 M E) ∧
    (∀ s, ContinuousOn (frameMatrix_2 M E s) {τ | SiegelImpl τ}) ∧
    (∀ Q ∉ idealMvPolynomial_3 M E, ∀ τ, SiegelImpl τ →
      τ ∈ closure {τ' | SiegelImpl τ' ∧ aeval (fun s => frameMatrix_2 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ idealMvPolynomial_3 M E →
      IsIntegral (MvPolynomialFrameCarrier M E)
        (algebraMap (MvPolynomialFrameCarrier M E) (FractionRing (MvPolynomialFrameCarrier M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (MvPolynomialFrameCarrier M E) (FractionRing (MvPolynomialFrameCarrier M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | SiegelImpl τ} ∧ ∀ τ, SiegelImpl τ →
        aeval (fun s => frameMatrix_2 M E s τ) Q * v τ =
          aeval (fun s => frameMatrix_2 M E s τ) P

def FramePolynomialCondition_2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (arithmeticAbelianHeights_2 g * (q.natDegree - i))) ∧
      ∀ τ, SiegelImpl τ →
        (q.map (aeval (R := ℚ) (expInProof M τ)).toRingHom).eval (genFinsuppMembership M τ f) = 0

def EmptyElimCondition : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    MatrixSiegelCondition g M (ε := Empty) Empty.elim Empty.elim

end WeightedHomogeneousComponentHasSumTheory

open WeightedHomogeneousComponentHasSumTheory

def FrameCondition_14 : Prop := MvPolynomialFrameCondition_4 → MvPolynomialFrameCondition_9

def FrameCondition_17 : Prop :=
  MvPolynomialFrameCondition_4 → SymplecticGroupMatrixCondition → MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 →
    MatrixMvPolynomialCondition_12 → MatrixExpCondition → MvPolynomialFrameCondition

def FrameCondition_15 : Prop := MvPolynomialFrameCondition → MvPolynomialAevalCondition_12

def FrameCondition_9 : Prop :=
  MatrixSiegelCondition_118 → MvPolynomialFrameCondition_2 → IsDomainFiniteTypeCondition_5 → MvPolynomialFrameCondition_3 → MvPolynomialFrameCondition_9 →
    MatrixSiegelCondition_76 → ExpContinuousOnCondition → MatrixContinuousOnCondition → FramePolynomialCondition_2

def FrameCondition_13 : Prop :=
  FramePolynomialCondition_2 → MvPolynomialFrameCondition_3 → MatrixSiegelCondition_76 → ExpContinuousOnCondition →
    MatrixContinuousOnCondition → MatrixContinuousOnCondition_2 → EmptyElimCondition

end Arithmetic.AbelianHeights
