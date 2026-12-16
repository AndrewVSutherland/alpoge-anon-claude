import P.NumberFieldHouses.SlopeTwoReduction.FactorialOrderConditionTop

open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction.FactorialOrderCondition

theorem powBoundInProof_643 (r : ℕ) (hr : 1 ≤ r) : 100 * ((existsSubalgebraAlgebraicIndependent r : ℝ) * (r ^ 2 + 2)) ≤ (numberFieldAbcStatement r : ℝ) ^ 3 := by
  have h₁ : 100 * (existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2)) ≤ 50 * existsSubalgebraAlgebraicIndependent r * symbolInProof r := by
    rw [show 100 * (existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2)) = 50 * existsSubalgebraAlgebraicIndependent r * (2 * (r ^ 2 + 2)) by ring]
    refine Nat.mul_le_mul_left _ ?_
    unfold symbolInProof
    nlinarith [Nat.zero_le r, Nat.zero_le (r ^ 2), Nat.zero_le (r ^ 3)]
  exact_mod_cast (h₁.trans (expIff r hr)).trans (Nat.le_self_pow three_ne_zero _)

theorem massLeMul {α β : Type} [Fintype β] (S : Finset α) {up N δ mass : α → ℝ} {mult V o : β → ℝ} {T r d θ R K : ℝ}
    (hENNRealGt : ∀ v, 0 ≤ mass v) (hmult : ∀ v, 0 ≤ mult v) (ho : ∀ v, 0 ≤ o v)
    (hupImpl : ∀ v ∈ S, up v ≤ 16 * T * (r ^ 2 + 2) * (N v + δ v)) (hV : ∀ v, |V v| ≤ (8 * T + 3) * o v + (46 * T + 20) * r)
    (hm : ∑ v, mult v = d) (hN : ∑ v ∈ S, N v * mass v + ∑ v, mult v * o v ≤ d * (3 * θ))
    (hδ : ∑ v ∈ S, δ v * mass v ≤ d * R) (hR : R ≤ θ) (hθ : 4 * r ≤ θ) (hT : 1 ≤ T) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hK : 100 * (T * (r ^ 2 + 2)) ≤ K) : ∑ v ∈ S, up v * mass v + ∑ v, mult v * |V v| ≤ d * (K * θ) := by
  have hc : T ≤ T * (r ^ 2 + 2) := le_mul_of_one_le_right (by linarith) (by nlinarith)
  rw [mul_assoc 16 T] at hupImpl
  generalize T * (r ^ 2 + 2) = c at *
  have h₁ : ∑ v ∈ S, up v * mass v ≤ 16 * c * (∑ v ∈ S, N v * mass v + ∑ v ∈ S, δ v * mass v) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hvImpl => by nlinarith [mul_le_mul_of_nonneg_right (hupImpl v hvImpl) (hENNRealGt v)]
  have h₂ : ∑ v, mult v * |V v| ≤ 16 * c * ∑ v, mult v * o v + 17 * c * θ * d := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have : |V v| ≤ 16 * c * o v + 17 * c * θ := by
      nlinarith [hV v, mul_le_mul_of_nonneg_right (show 8 * T + 3 ≤ 16 * c by linarith) (ho v),
        mul_le_mul_of_nonneg_right (show 46 * T + 20 ≤ 68 * c by linarith) hr,
        mul_le_mul_of_nonneg_left hθ (show 0 ≤ c by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this (hmult v)]
  have h₃ : 0 ≤ d * θ := mul_nonneg hd (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hR hd)) (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_right hK h₃, mul_nonneg (show 0 ≤ c by linarith) h₃]

end Arithmetic.Flat.SlopeTwoReduction.FactorialOrderCondition
