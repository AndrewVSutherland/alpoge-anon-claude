module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open MvPolynomial Matrix

def MatrixSiegelCondition_102 (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), SiegelImpl τ₁ → SiegelImpl τ₂ →
    elimInProof_13 M τ₁ z₁ s₁ t₁ = elimInProof_13 M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * matrixElim M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixElim M τ₂ z₂ I

def ContinuousOnCondition_2 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CharZeroDerivationRankGermData g M, ContinuousOn (matrixSiegel_3 M I) (zeroLocusEval_2 g M)

def MatrixSiegelCondition_104 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
    (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) d)
      (h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
      𝒢.EqnMonicCondition (idealMvPolynomial_10 g M) h ∧
      (∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M), eval x h ≠ 0 → x ∈ zeroLocusEval_2 g M) ∧
      eval (𝒢.imLmEqReLm (elimInProof_14 M τ z₀)) 𝒢.metricStrictBound ≠ 0

def MatrixSiegelCondition_121 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
      expInProof M τ b ≠ 0 → (∃ z, matrixElim M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
        IsWeightedHomogeneousElimCondition A d e ∧ IsWeightedHomogeneousElimCondition B d e ∧ MatrixSiegelCondition_77 M I b A B ∧
          ∃ z, eval (elimInProof_14 M τ z) B ≠ 0 ∧ matrixElim M τ z I ≠ 0

def MatrixSiegelCondition_105 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
      expInProof M τ b ≠ 0 → (∃ z, matrixElim M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ subfieldInProof_15 M) ∧ (∀ m, B.coeff m ∈ subfieldInProof_15 M) ∧
        IsWeightedHomogeneousElimCondition A d e ∧ IsWeightedHomogeneousElimCondition B d e ∧ MatrixSiegelCondition_77 M I b A B ∧
          ∃ z, eval (elimInProof_14 M τ z) B ≠ 0 ∧ matrixElim M τ z I ≠ 0

def ZeroLocusEvalCondition_3 (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M),
    (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
      eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) →
    (∃ c : CharZeroDerivationRankGermData g M, x (Sum.inr c) ≠ 0) → x ∈ matrixSiegel g M

def MatrixSiegelCondition_101 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
    (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (elimInProof_14 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), SiegelImpl τ' →
        elimInProof_13 M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), SiegelImpl τ'' ∧
          elimInProof_13 M τ'' z' s' r' = elimInProof_13 M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def MatrixSiegelCondition_92 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0

def MatrixSiegelCondition_98 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CharZeroDerivationRankGermData g M, matrixElim M τ z I ≠ 0

def MatrixSiegelCondition_146 (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, MinCondition c (matrixInProof_70 γ τ)

def ArithmeticAbelianHeightsCondition_26 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ MatrixSiegelCondition_146 g (c g)

def ArithmeticAbelianHeightsCondition_426 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ MvPolynomialIsWeightedHomogeneous_4 g M (N g M)

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
