import P.SearchHeights.TowerFactorials.Count8
import P.SearchHeights.TowerFactorials.PowLeTower

noncomputable section
namespace ArithmeticImpl.QuotOneLeTwoPowTheory
open AbcStatementImpl ArithmeticImpl.V.depthInProof PowLtPowRightAddRightCommTheory

namespace SizeDepthCondition_3

theorem logLePow_9 {a b L : ℕ} (hb : b + 2 ≤ size L) : rankLePow a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [rankLePow]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem powLeSize {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact powLeSize hf m (hf b L hb)

theorem addLeSize (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end SizeDepthCondition_3

open SizeDepthCondition_3 in
/-- `sizeDepth_3` for an arbitrary function `f` in place of `rankLePow (g + 1)`, with the one property of it the proof uses.
Stated for `rankLePow (g + 1)` itself, whose values are towers of exponentials, the same proof makes con-leche and con-ron
exhaust their reduction budget ("fuel exhausted: whnfCore"). -/
theorem sizeDepth_3_gen (g K s : ℕ) (f : ℕ → ℕ) (hK : 99 ^ 9 * (2 * (g + 1) + 1) = K)
    (hs : 10 ^ 5 * (g + 1 + 1) + 1 = s) (hstepImpl : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    (f^[K])^[(2 * f^[K] (f^[K] g) + 1) * f^[K] g] g ≤ size (depth g) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have tendstoAtTop_26 : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := addLeSize g
  have hP : f^[K + K] g ≤ towerImpl 2 (g + (K + K) * s) := by
    have := powLeSize hstepImpl (K + K) hg0
    exact (by omega : f^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : f^[K] g ≤ towerImpl 2 (g + (K + K) * s) := by
    have := powLeSize hstepImpl K hg0
    exact (by omega : f^[K] g ≤ size (g + K * s)).trans (towerBoundInProof 2 (by omega))
  generalize f^[K + K] g = P at hP ⊢
  generalize f^[K] g = Q at hQ ⊢
  have h3 := powLeSize hstepImpl (K * ((2 * P + 1) * Q)) hg0
  have logHeightInProof_11 : P + P ≤ towerImpl 2 (g + (K + K) * s + 1) := addLeTower hP hP (by omega) (by omega)
  have hValueNeZero_24 : 2 * P + 1 ≤ towerImpl 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact addLeTower_2 logHeightInProof_11 (by omega)
  have hN : (2 * P + 1) * Q ≤ towerImpl 2 (g + (K + K) * s + 3) := mulLeTower hValueNeZero_24 hQ (by omega) (by omega)
  have hD : K * s ≤ towerImpl 2 (g + (K + K) * s) := nLeTower (by omega)
  have transcendentalZMod : K * ((2 * P + 1) * Q) * s ≤ towerImpl 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact mulLeTower hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ towerImpl 2 (10 ^ 24 * (g + 2) ^ 2) :=
    addLeTower (nLeTower (Nat.le_add_right g ((K + K) * s))) transcendentalZMod (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (towerBoundInProof 2 h4))


open SizeDepthCondition_3 in
theorem sizeDepth_3 : QuotOneLeTwoPowTheory.SizeDepthCondition_3 := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((rankLePow (g + 1))^[K])^[(2 * (rankLePow (g + 1))^[K] ((rankLePow (g + 1))^[K] g) + 1) *
    (rankLePow (g + 1))^[K] g] g ≤ size (depth g)
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  exact sizeDepth_3_gen g K s (rankLePow (g + 1)) hK hs fun b L hb => by
    rw [← hs]
    exact logLePow_9 hb
end ArithmeticImpl.QuotOneLeTwoPowTheory
