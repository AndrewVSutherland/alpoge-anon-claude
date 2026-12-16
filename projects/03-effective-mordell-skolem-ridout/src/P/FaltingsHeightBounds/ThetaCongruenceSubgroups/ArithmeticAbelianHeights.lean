import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialAckCondition
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSiegelMatrix


noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix ThetaEmbeddingBounds

theorem minFactorialPos (g : ℕ) : 0 < minFactorial g := by
  unfold minFactorial factorialInProof_83 arithmeticAbelianHeights_33
  exact lt_min (by positivity) (by norm_num)

theorem minFactorialBound (g : ℕ) : minFactorial g ≤ 1 / 2 :=
  min_le_right _ _

theorem arithmeticAbelianHeights_161 (h : DimConditionCondition_5) :
    MinFactorialCondition :=
  fun g M hM => h g _ (minFactorialPos g) M hM

theorem arithmeticAbelianHeights_212 (hS : MatrixSymplecticGroupCondition_15)
    (hE : ArithmeticAbelianHeightsCondition_116) : ArithmeticAbelianHeightsCondition_155 :=
  hE hS

theorem valuePos_142 (hS : MatrixSymplecticGroupCondition_15)
    (hE : ArithmeticAbelianHeightsCondition_116) :
    ∀ g : ℕ, 0 < 4 ∧ MatrixSymplecticGroupCondition_4 g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem hcongHunit (hL : ArithmeticAbelianHeightsCondition_110)
    (hV : ArithmeticAbelianHeightsCondition_127) (hQ : ArithmeticAbelianHeightsCondition_148)
    (hN : MatrixSymplecticGroupCondition_14) (hInj : MatrixSiegelCondition_18)
    (hnz : MatrixSiegelCondition_3) : ArithmeticAbelianHeightsCondition_142 := by
  have frameInProof_14 := hL hInj hnz
  have hV4 := hV dvdReflTwoPos matrixInProof_445
    symplecticGroupUniv siegelMatrixExpIdentity
    matrixFromBlocks_2 fromBlocksCast
  have hMapSubLeIdentity := hQ dvdReflTwoPos hV4
  intro g M hM hdivImpl γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    frameInProof_14 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) hdivImpl) γ hγ hcong τ hτ A h hθ
  have h0 := hN frameInProof_14 hMapSubLeIdentity g M hM hdivImpl γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem valuePos_125 (hL : ArithmeticAbelianHeightsCondition_110)
    (hV : ArithmeticAbelianHeightsCondition_127) (hQ : ArithmeticAbelianHeightsCondition_148)
    (hN : MatrixSymplecticGroupCondition_14) (hInj : MatrixSiegelCondition_18)
    (hnz : MatrixSiegelCondition_3) : ∀ g : ℕ, 0 < 12 ∧ MatrixSymplecticGroupCondition_3 g 12 :=
  fun g => ⟨by norm_num, hcongHunit hL hV hQ hN hInj hnz g⟩

theorem arithmeticAbelianHeights_231 (h4 : AckCondition_9) (hP : AckCondition_7)
    (hD : ExpCondition_27) (hc : MinFactorialCondition_2) (hχ : ExpCondition_29)
    (hF : ExpCondition_20) (hZImpl : AckConditionExpConditionCondition_3)
    (hX : AckConditionExpConditionCondition) (hJImpl : AckConditionExpConditionCondition_2)
    (hS : FactorialAckCondition_2) (hb : FactorialAckCondition_4) (hPL : AckConditionMinFactorialCondition) :
    MinFactorialAckCondition :=
  ⟨hZImpl h4 hD hc, hX h4 hc hχ, hJImpl h4 hc hF, hS, hb,
    hPL h4 hP (hZImpl h4 hD hc) (hX h4 hc hχ) (hJImpl h4 hc hF)⟩

end Arithmetic.AbelianHeights

