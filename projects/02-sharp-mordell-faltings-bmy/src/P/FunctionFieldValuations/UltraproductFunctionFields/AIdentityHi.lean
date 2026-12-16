import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
namespace MulLeMulIffLeftMulLeMulIffRightTheory

theorem aIdentity {L : Type} [Field L] (U : ValuationSubring L) {n : ℕ} {B : Fin n → L} (h : B ≠ 0) {j : Fin n}
    (hj : ∀ j', U.valuation (B j') ≤ U.valuation (B j)) : 0 < U.valuation (B j) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  exact ((Valuation.pos_iff _).2 ha).trans_le (hj a)

end MulLeMulIffLeftMulLeMulIffRightTheory
open MulLeMulIffLeftMulLeMulIffRightTheory

theorem aIdentityHi (_h : ValuationData_7) : SizePolyCentreClassesData := by
  rintro L _ U n₁ n₂ k A B γ hk hB ⟨g0Impl, i, j, hi, hj, e⟩
  have b0Impl := aIdentity U hB hj
  refine ⟨?_, ?_⟩
  · rintro γ' ⟨-, i', j', hi', hj', e'⟩
    rw [le_antisymm (hi i') (hi' i), le_antisymm (hj j') (hj' j), e] at e'
    exact (pow_left_inj₀ zero_le zero_le hk.ne').1 (mul_right_cancel₀ b0Impl.ne' e')
  rintro n₃ n₄ k' A' B' γ' hk' hB' ⟨mInProof_2, i', j', hi', hj', e'⟩
  have hValuePos_42 := aIdentity U hB' hj'
  have key : U.valuation (A i) ^ k' * U.valuation (B' j') ^ k ≤ U.valuation (B j) ^ k' * U.valuation (A' i') ^ k ↔
      U.valuation γ ≤ U.valuation γ' := by
    rw [e, e', mul_pow, mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hValuePos_42 k), mul_comm,
      mul_le_mul_iff_right₀ (pow_pos b0Impl k'), ← pow_mul, ← pow_mul, mul_comm k' k,
      pow_le_pow_iff_left₀ zero_le zero_le (mul_pos hk hk').ne']
  rw [← key]
  constructor
  · rintro ⟨j₀, i₀, H⟩
    obtain ⟨G, hG, hDLeG⟩ := H i j'
    have hMulEqLam_2 := congrArg U.valuation hDLeG
    simp only [one_mul, map_mul, map_pow] at hMulEqLam_2
    rw [hMulEqLam_2]
    refine (mul_le_of_le_one_left' ((U.valuation_le_one_iff G).2 hG)).trans ?_
    exact mul_le_mul' (pow_le_pow_left' (hj j₀) _) (pow_le_pow_left' (hi' i₀) _)
  · intro H
    have p : 0 < U.valuation (B j ^ k' * A' i' ^ k) := by
      rw [map_mul, map_pow, map_pow, e']
      exact mul_pos (pow_pos b0Impl _) (pow_pos (mul_pos (pow_pos ((Valuation.pos_iff _).2 mInProof_2) _) hValuePos_42) _)
    refine ⟨j, i', fun a b => ⟨A a ^ k' * B' b ^ k / (B j ^ k' * A' i' ^ k), ?_, ?_⟩⟩
    · refine (U.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ p]
      simp only [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_left' (hi a) _) (pow_le_pow_left' (hj' b) _)).trans H
    · rw [one_mul, div_mul_cancel₀ _ ((Valuation.pos_iff _).1 p)]

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
