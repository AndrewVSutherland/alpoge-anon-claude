module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.NumberFieldTopFormModelCondition
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_423 : Prop := MatrixSiegelCondition_119 → MatrixSiegelCondition_40

def ArithmeticAbelianHeightsCondition_444 : Prop := MatrixSiegelCondition_119 → MatrixSiegelCondition_35

def ArithmeticAbelianHeightsCondition_338 : Prop :=
  NumberFieldMvPolynomialCondition_63 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_33 g M hM) →
    MatrixSiegelCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_27 → MatrixSiegelCondition_178 → MatrixSiegelCondition_132

theorem dvdDvd_11 (reflInProof_9 : MatrixSiegelCondition_11) (h₃ : TopFormModelCondition)
    (h₄ : TopFormModelCondition_2) (h₆ : TopFormModelCondition_4) (h₇ : TopFormModelCondition_3)
    (h₈ : ∀ g, @NumberFieldTopFormModelCondition_12 g) (h₉ : ∀ g, @NumberFieldTopFormModelCondition_9 g) (hAn : MatrixSiegelCondition)
    (reflInProof_12 : AnalyticOnNhdUnivCondition) (reflInProof_13 : MatrixSiegelCondition_27) (hMulDistinct_3 : MatrixSiegelCondition_15)
    (overIndep_2 : MatrixSiegelCondition_31) (hLoc : MatrixSiegelCondition_30) (reflInProof_16 : MatrixSiegelCondition_132)
    (reflInProof_17 : ArithmeticAbelianHeightsCondition_74) (reflInProof_20 : ArithmeticAbelianHeightsCondition_63) (reflInProof_19 : ArithmeticAbelianHeightsCondition_89)
    (reflInProof_18 : ArithmeticAbelianHeightsCondition_80) (reflInProof_10 : ArithmeticAbelianHeightsCondition_60)
    (reflInProof_14 : ArithmeticAbelianHeightsCondition_61) (spanInProof_20 : ArithmeticAbelianHeightsCondition_71)
    (iSupConstZero_2 : MatrixSiegelCondition_119) (argumentInProof_100 : ArithmeticAbelianHeightsCondition_444)
    (argumentInProof_91 : ArithmeticAbelianHeightsCondition_423) (h₁₁ : ∀ g, @NumberFieldTopFormModelCondition_6 g) (hH : NumberFieldTopFormModelCondition_17) :
    MatrixSiegelCondition_141 :=
  dvdDvd_3 reflInProof_9 h₃ h₄ h₆ h₇ h₈ h₉ hAn reflInProof_12 reflInProof_13 hMulDistinct_3 overIndep_2 hLoc reflInProof_16 reflInProof_17
    reflInProof_20 reflInProof_19 reflInProof_18 reflInProof_10 reflInProof_14 spanInProof_20 (argumentInProof_100 iSupConstZero_2) h₁₁ (argumentInProof_91 iSupConstZero_2) hH

end Arithmetic.AbelianHeights
