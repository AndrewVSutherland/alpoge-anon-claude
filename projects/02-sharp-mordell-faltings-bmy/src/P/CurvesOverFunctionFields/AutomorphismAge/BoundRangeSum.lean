import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem boundRangeSum : CardConditionDistConditionCondition := by
  intro n D m n2Impl boundRange sum valuationLePow
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨b1Impl, b2Impl⟩ := cut k (by omega)
  have b3Impl := sum_le_card_nsmul (range k) _ _ fun i _ => valuationLePow i
  rw [← mul_sum, card_range, smul_eq_mul] at b3Impl
  have b4Impl := Nat.mul_le_mul_right D k1Impl
  have pointSubmoduleLePow : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have phiInProof : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul k3 (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans phiInProof, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end Arithmetic.FunctionFieldCurves.AutomorphismAge
