module
public import P.FaltingsHeightBounds.HeightConjectureDefs.TopFormModel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module

def MatrixSiegelCondition_21 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
        2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d

def ComputableCondition_16 : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      MatrixSiegelCondition_21 M₀ C

def MatrixSiegelCondition_100 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.eReal ≤
            (((g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d : ℝ) : EReal)

def ComputableCondition_137 : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      MatrixSiegelCondition_100 M₀ C

def ArithmeticAbelianHeightsCondition_32 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M →
    FinrankSizeCondition g M ((arithmeticAbelianHeights_2 g : ℝ) - 1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

def ArithmeticAbelianHeightsCondition_37 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → ∀ n : ℕ,
    MatrixSiegelCondition_83 g M (1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

theorem existsNatOneDivLtKey {M₀ : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : MatrixSiegelCondition_21 M₀ C) :
    MatrixSiegelCondition_4 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, fun M hM hdvd d => ⟨C g n M d, fun τ hτ L _ _ i y hd hy => ?_⟩⟩
  have key := h' M hM hdvd d τ hτ L i y hd hy
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := logNonneg L
  have : (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| ≤ (g + ε) * Real.log |(discr L : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

theorem arithmeticAbelianHeights_287 (h : ComputableCondition_16) : MatrixSiegelCondition_4 := by
  obtain ⟨M₀, C, -, -, hC⟩ := h
  exact existsNatOneDivLtKey hC

end Arithmetic.AbelianHeights
