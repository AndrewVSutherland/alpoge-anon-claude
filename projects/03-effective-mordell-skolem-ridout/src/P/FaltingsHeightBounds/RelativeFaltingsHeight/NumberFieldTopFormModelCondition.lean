module
public import P.FaltingsHeightBounds.ThetaAffineCharts.DvdDvd
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

def MatrixSiegelCondition_40 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∀ w, m.eReal_2 w ≠ ⊥

def MatrixSiegelCondition_141 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ h : ℝ, m.eReal = (h : EReal)

def NumberFieldTopFormModelCondition_17 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.Regular → (∀ w, m.eReal_2 w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.eReal_2 w ≤ (normalizedLogAbs w w c : EReal)) →
    (Function.support m.eReal_2).Finite → ∃ h : ℝ, m.eReal = (h : EReal)

theorem dvdDvd_7 (hB : MatrixSiegelCondition_57) (evenIffTwoDvd_2 : MatrixSiegelCondition_40)
    (hH : NumberFieldTopFormModelCondition_17) : MatrixSiegelCondition_141 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := evenIffTwoDvd_2 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem dvdDvd_3 (reflInProof_9 : MatrixSiegelCondition_11) (h₃ : TopFormModelCondition)
    (h₄ : TopFormModelCondition_2) (h₆ : TopFormModelCondition_4) (h₇ : TopFormModelCondition_3)
    (h₈ : ∀ g, @NumberFieldTopFormModelCondition_12 g) (h₉ : ∀ g, @NumberFieldTopFormModelCondition_9 g) (hAn : MatrixSiegelCondition)
    (reflInProof_12 : AnalyticOnNhdUnivCondition) (reflInProof_13 : MatrixSiegelCondition_27) (hMulDistinct_3 : MatrixSiegelCondition_15)
    (overIndep_2 : MatrixSiegelCondition_31) (hLoc : MatrixSiegelCondition_30) (reflInProof_16 : MatrixSiegelCondition_132)
    (reflInProof_17 : ArithmeticAbelianHeightsCondition_74) (reflInProof_20 : ArithmeticAbelianHeightsCondition_63) (reflInProof_19 : ArithmeticAbelianHeightsCondition_89)
    (reflInProof_18 : ArithmeticAbelianHeightsCondition_80) (reflInProof_10 : ArithmeticAbelianHeightsCondition_60)
    (reflInProof_14 : ArithmeticAbelianHeightsCondition_61) (spanInProof_20 : ArithmeticAbelianHeightsCondition_71)
    (finrankLog_3 : MatrixSiegelCondition_35) (h₁₁ : ∀ g, @NumberFieldTopFormModelCondition_6 g)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (hH : NumberFieldTopFormModelCondition_17) : MatrixSiegelCondition_141 :=
  dvdDvd_7
    (dvdDvd
      (arithmeticAbelianHeights_99 reflInProof_9 h₃ h₄
        (arithmeticAbelianHeights_68 reflInProof_9 hAn reflInProof_12 reflInProof_13 hMulDistinct_3 overIndep_2 hLoc reflInProof_16 reflInProof_17 reflInProof_20
          reflInProof_19 reflInProof_18 reflInProof_10 reflInProof_14 spanInProof_20) h₆ h₇ h₈ h₉)
      finrankLog_3 h₁₁)
    evenIffTwoDvd_2 hH

end Arithmetic.AbelianHeights
