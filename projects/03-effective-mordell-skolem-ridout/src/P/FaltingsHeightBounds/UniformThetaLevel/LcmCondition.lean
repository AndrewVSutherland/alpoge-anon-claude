module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.SiegelReductionConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open MvPolynomial Matrix

variable {g M : ℕ}

def ClosureMatrixSiegelCondition_3 (g M : ℕ) : Prop :=
  ∀ x ∈ closure (matrixSiegel g M),
    (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
      eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) →
    (∃ c : CharZeroDerivationRankGermData g M, x (Sum.inr c) ≠ 0) → x ∈ matrixSiegel g M

def MatrixSiegelCondition_66 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CharZeroDerivationRankGermData g M, matrixElim M τ z I ≠ 0

def MatrixSiegelCondition_133 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def MatrixSiegelCondition_138 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' →
    (∀ p q, ExpCondition_8 2 τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)) →
      ∀ z, ∃ z', ExpCondition_8 2 τ τ' z z'

def MatrixSiegelCondition_112 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' → ExpCondition_9 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ

def MatrixSiegelCondition_197 (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ₁ → SiegelImpl τ₂ → ExpCondition_9 M τ₁ τ₂ →
    ∀ z, ∃ z', ExpCondition_8 M τ₁ τ₂ z z'

def MatrixSiegelCondition_45 (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ y : CharZeroDerivationRankGermData g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CharZeroDerivationRankGermData g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (expInProof_9 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • expInProof_9 2 τ z

def MatrixMvPolynomialCondition_8 (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ), SiegelImpl τ →
      G.IsHomogeneous k →
      (∀ p q, eval (expInProof_9 N τ (elimCexp τ (m g N k) p q)) G = 0) →
        ∀ z, eval (expInProof_9 N τ z) G = 0

def MatrixSymplecticGroupCondition_26 (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ,
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
        ∀ τ, SiegelImpl τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * ε c * expInProof_2 M τ z c

def ArithmeticAbelianHeightsCondition_455 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ZeroLocusEvalCondition_3 g M

def ArithmeticAbelianHeightsCondition_333 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_197 g M

def ArithmeticAbelianHeightsCondition_441 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → CoprimeExpCondition g M hM

def maxInProof_50 (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def lcmInProof_2 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def lcmInProof (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def ArithmeticAbelianHeightsCondition_136 : Prop :=
  MatrixSymplecticGroupCondition_26 fun _ N => 2 * N

def ArithmeticAbelianHeightsCondition_113 : Prop :=
  MatrixIsSymmCondition_2 → MatrixSiegelCondition_3 → MatrixSiegelCondition_13 →
    MatrixSiegelCondition_9 → MatrixSiegelCondition_51 → MatrixSiegelCondition_80 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), MatrixSiegelCondition_45 k →
      MatrixMvPolynomialCondition_8 m → MatrixSymplecticGroupCondition_26 K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → MatrixSiegelCondition_197 g M

def MaxCondition_20 : Prop :=
  MatrixSymplecticGroupCondition → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_6 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → MatrixSiegelCondition_146 g c →
      (∀ M : ℕ, B ≤ M → MatrixSiegelCondition_66 g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → MatrixSiegelCondition_98 g M

def MaxCondition_28 : Prop :=
  MatrixSymplecticGroupCondition → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_6 →
    MatrixSiegelCondition_28 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → MatrixSiegelCondition_146 g c →
      (∀ M : ℕ, B ≤ M → MatrixSiegelCondition_133 g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → ClosureMatrixSiegelCondition_3 g M

def ArithmeticAbelianHeightsCondition_195 : Prop :=
  IsPrimeCondition_3 → MvPolynomialAevalCondition_15 → MatrixSiegelCondition_5 → MatrixSiegelCondition_6 →
    IdealMvPolynomialCondition_20 → IdealMvPolynomialCondition_24 → PolynomialMvPolynomialCondition_6 →
    IdealMvPolynomialCondition_15 →
    ∀ g M : ℕ, 0 < M → MatrixSiegelCondition_92 g M → MatrixSiegelCondition_98 g M →
      ClosureMatrixSiegelCondition_3 g M → ZeroLocusEvalCondition_3 g M

def ArithmeticAbelianHeightsCondition_177 : Prop :=
  MatrixSiegelCondition_2 → CoprimeToEmbeddingCondition → MatrixSiegelCondition_3 → ExpModLtCondition →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → ZeroLocusEvalCondition_3 g M → MatrixSiegelCondition_197 g M →
      CoprimeMatrixCondition g M hM → CoprimeMatrixCondition_4 g M hM

def MaxConditionMaxCondition : Prop :=
  MaxCondition_20 → MaxCondition_28 → ArithmeticAbelianHeightsCondition_195 →
  MvPolynomialAevalCondition_15 →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_92 g M) →
      ArithmeticAbelianHeightsCondition_26 c →
      (∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → MatrixSiegelCondition_133 g (c g) M) →
      ArithmeticAbelianHeightsCondition_455 (maxInProof_50 L B B')

def LcmCondition : Prop :=
  ArithmeticAbelianHeightsCondition_177 → MatrixSiegelCondition_19 → MatrixSiegelCondition_24 → MatrixSiegelCondition_3 →
    ∀ L L' : ℕ → ℕ, ArithmeticAbelianHeightsCondition_455 L → ArithmeticAbelianHeightsCondition_333 L' →
      ArithmeticAbelianHeightsCondition_441 (lcmInProof L L')

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
