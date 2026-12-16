import P.BombieriLangHeights.AmpleCotangent.LogConditionCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open Module

namespace LogConditionCondition_10

theorem xLtCard {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem addLeMax_3 {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end LogConditionCondition_10

theorem hcardEqZeroOrPos : LogConditionCondition_10 := by
  intro leOfDvd_2 lKCondition subfieldInProof_129 iSupConstZero_3 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ hcardInProof_10 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := leOfDvd_2 F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := lKCondition F ι τ n Λ ρ s z q y hq hcard hm hW hΛ hcardInProof_10 htan hind
    have hlim := subfieldInProof_129 q s.k s.m N₀ _ _ _ _ s.pos hN
    have hqnImpl : q ≤ n := by have := LogConditionCondition_10.xLtCard z y hind; omega
    have hC := iSupConstZero_3 n q s.m s.pos hqnImpl hm
    exact hlim.trans (LogConditionCondition_10.addLeMax_3 (by positivity) hC)

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
