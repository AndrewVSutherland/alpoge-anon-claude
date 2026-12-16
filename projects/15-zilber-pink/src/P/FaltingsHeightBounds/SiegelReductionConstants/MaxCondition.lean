module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6
public import P.FaltingsHeightBounds.SiegelReduction.Matrix
public import P.FaltingsHeightBounds.SiegelReductionConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def MatrixPosDefCondition_14 (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, matrixInProof_340 Y U i i ≤ C g * Y.det

def arithmeticAbelianHeights_33 (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def ArithmeticAbelianHeightsCondition_122 : Prop :=
  MatrixPosDefCondition_14 arithmeticAbelianHeights_33

def MatrixPosDefCondition_13 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def factorialInProof_83 (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def FactorialCondition_14 : Prop :=
  ∀ C : ℕ → ℝ, MatrixPosDefCondition_14 C → MatrixPosDefCondition_13 (factorialInProof_83 C)

def MinCondition_3 : Prop :=
  ∀ c : ℕ → ℝ, MatrixSymplecticGroupCondition → MatrixPosDefCondition_13 c → MatrixSiegelCondition_65 →
    ArithmeticAbelianHeightsCondition_26 fun g => min (c g) (1 / 2)

def expInProof_44 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def cardExp (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (arithmeticAbelianHeights g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      expInProof_44 g c) + 1⌋₊ + 1

def MatrixSiegelCondition_181 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0

def CardExpCondition_3 : Prop :=
  MatrixSiegelCondition_181 cardExp

def MatrixSiegelCondition_143 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0

def MaxCondition_36 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), MatrixSymplecticGroupCondition → ArithmeticAbelianHeightsCondition_26 c →
    MatrixSiegelCondition_181 M₁ → SymplecticGroupMatrixCondition_4 →
      MatrixSiegelCondition_143 fun g => 2 * max (M₁ g (c g)) 1

def expInProof_51 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def expInProof_28 (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * expInProof_51 g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def MatrixSiegelCondition_179 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ExpCondition_23 : Prop :=
  MatrixSiegelCondition_179 expInProof_28

def ClosureMatrixSiegelCondition (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (matrixSiegel_2 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧ eval x (mvPolynomialInProof_24 T) ≠ 0) →
        x ∈ matrixSiegel_2 g M

def MaxCondition_22 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), MatrixSymplecticGroupCondition → ArithmeticAbelianHeightsCondition_26 c →
    SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_5 → MatrixSiegelCondition_179 M₁ →
      ClosureMatrixSiegelCondition fun g => 2 * max (M₁ g (c g)) 1

def ZeroLocusEvalCondition_5 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_17 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧ eval x (mvPolynomialInProof_24 T) ≠ 0) →
        x ∈ matrixSiegel_2 g M

def ArithmeticAbelianHeightsCondition_166 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, IsPrimeCondition_4 → MvPolynomialAevalCondition_12 → MatrixSiegelCondition_143 L₁ →
    MatrixSiegelCondition_5 → ClosureMatrixSiegelCondition L₂ → IdealMvPolynomialCondition_20 →
      IdealMvPolynomialCondition_24 → PolynomialMvPolynomialCondition_6 → IdealMvPolynomialCondition_15 →
        ZeroLocusEvalCondition_5 fun g => L₁ g * L₂ g

def ClosureEvalCondition (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (frameInProof_39 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) → x ∈ frameInProof_39 g M

def ArithmeticAbelianHeightsCondition_463 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), MatrixSymplecticGroupCondition → ArithmeticAbelianHeightsCondition_26 c →
    SymplecticGroupToEmbeddingCondition_2 → MatrixSiegelCondition_5 → MatrixSiegelCondition_50 → MatrixSiegelCondition_179 M₁ →
      ClosureEvalCondition fun g => 2 * (M₁ g (c g) + 1)

def ZeroLocusEvalCondition_6 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_19 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) → x ∈ frameInProof_39 g M

def ArithmeticAbelianHeightsCondition_457 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, IsPrimeCondition_6 → MvPolynomialFrameCondition_6 →
    MatrixSiegelCondition_143 L₁ → MatrixSiegelCondition_5 → MatrixSiegelCondition_50 →
      ClosureEvalCondition L₂ → IdealMvPolynomialCondition_20 → IdealMvPolynomialCondition_24 →
        PolynomialMvPolynomialCondition_6 → IdealMvPolynomialCondition_15 → ZeroLocusEvalCondition_6 fun g => L₁ g * L₂ g

def MvPolynomialFrameCondition_8 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
      (∃ τ, SiegelImpl τ ∧ eval (frameInProof_23 M τ) h ≠ 0) ∧
      ∀ x : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
          (∀ τ, SiegelImpl τ → eval (frameInProof_23 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, SiegelImpl τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * expInProof M τ c)
            (fun f => s ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f)

def ArithmeticAbelianHeightsCondition_453 : Prop :=
  ∀ L : ℕ → ℕ, ZeroLocusEvalCondition_6 L → MatrixSiegelCondition_2 →
    MvPolynomialFrameCondition_8 fun g => 4 * L g

def MatrixSiegelCondition_129 (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    MinCondition c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def arithmeticAbelianHeights_219 (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def ArithmeticAbelianHeightsCondition_328 : Prop :=
  MatrixSiegelCondition_129 arithmeticAbelianHeights_219

def MatrixSiegelCondition_173 (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      ∀ F : (Fin g → ℂ) → ℂ, DifferentiableExpCondition_4 (a + b) τ F → F ∈ submoduleInProof_142 a b τ

def ArithmeticAbelianHeightsCondition_117 : Prop :=
  ∀ K : ℕ → ℝ → ℝ, MatrixSiegelCondition_42 → MatrixSiegelCondition_43 → MatrixSiegelCondition_73 →
    MatrixSiegelCondition_129 K → MatrixSiegelCondition_173 fun g c => ⌈2 * K g c⌉₊ + 1

def MatrixSiegelCondition_131 (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ F : (Fin g → ℂ) → ℂ, DifferentiableExpCondition_4 (a + b) τ F → F ∈ submoduleInProof_142 a b τ

def MaxCondition_26 : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), MatrixSymplecticGroupCondition → ArithmeticAbelianHeightsCondition_26 c →
    MatrixSiegelCondition_173 N₀ → MatrixSymplecticGroupCondition_12 →
      MatrixSiegelCondition_131 fun g => max (N₀ g (c g)) 1

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
