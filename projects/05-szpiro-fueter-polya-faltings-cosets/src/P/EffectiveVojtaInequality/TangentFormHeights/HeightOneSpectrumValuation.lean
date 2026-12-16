import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated

namespace CardCondition_62

theorem addLePow_122 (r n : ℕ) (hn : 1 ≤ n) :
    natDegreeSupport r n + 1 ≤ (r + 1) * n * (arithmeticOrderOneCentersIsolated r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold natDegreeSupport
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem powBoundInProof_1106 (r n : ℕ) (hn : 1 ≤ n) :
    (natDegreeSupport r n + 1) ^ r ≤ arithmeticOrderOneCentersIsolated r n * (arithmeticOrderOneCentersIsolated r n + 1) ^ r := by
  calc (natDegreeSupport r n + 1) ^ r ≤ ((r + 1) * n * (arithmeticOrderOneCentersIsolated r n + 1)) ^ r :=
        Nat.pow_le_pow_left (addLePow_122 r n hn) r
    _ = arithmeticOrderOneCentersIsolated r n * (arithmeticOrderOneCentersIsolated r n + 1) ^ r := by rw [mul_pow]; rfl

end CardCondition_62

theorem heightOneSpectrumValuation_8 : CardCondition_62 := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (natDegreeSupport r n + 1) ^ r ≤ arithmeticOrderOneCentersIsolated r n * (arithmeticOrderOneCentersIsolated r n + 1) ^ r :=
        CardCondition_62.powBoundInProof_1106 r n hn
    _ < (arithmeticOrderOneCentersIsolated r n + 1) * (arithmeticOrderOneCentersIsolated r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (arithmeticOrderOneCentersIsolated r n + 1) ^ r * (arithmeticOrderOneCentersIsolated r n + 1) := Nat.mul_comm _ _

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
