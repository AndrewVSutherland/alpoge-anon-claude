import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated

private theorem powBoundInProof_1869 {r n : ℕ} (h : r + 1 ≤ n) : arithmeticOrderOneCentersIsolated r n ≤ (n + 2) ^ (2 * n) := by
  unfold arithmeticOrderOneCentersIsolated
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  calc ((r + 1) * n) ^ r ≤ ((n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hb r
    _ ≤ ((n + 2) ^ 2) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ (2 * n) := by rw [← pow_mul]

private theorem addLePow_122 {r n : ℕ} (h : r + 1 ≤ n) : natDegreeSupport r n + 1 ≤ (n + 2) ^ (2 * n + 3) := by
  unfold natDegreeSupport
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  have hX : 1 ≤ (n + 2) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
  calc (r + 1) * n * arithmeticOrderOneCentersIsolated r n + 1 ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * n) + 1 := by
        gcongr
        exact powBoundInProof_1869 h
    _ = (n + 2) ^ (2 * n + 2) + 1 := by rw [← pow_add]; ring_nf
    _ ≤ (n + 2) ^ (2 * n + 2) * (n + 2) := by nlinarith
    _ = (n + 2) ^ (2 * n + 3) := by rw [← pow_succ]

private theorem inlInrLePow_2 {r n : ℕ} (h : r + 1 ≤ n) : inlInr_15 r n ≤ (n + 2) ^ ((2 * n + 3) * n) := by
  unfold inlInr_15
  calc (natDegreeSupport r n + 1) ^ r ≤ ((n + 2) ^ (2 * n + 3)) ^ r := Nat.pow_le_pow_left (addLePow_122 h) r
    _ ≤ ((n + 2) ^ (2 * n + 3)) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ ((2 * n + 3) * n) := by rw [← pow_mul]

theorem powBoundUnfold_2 : InlInrCondition_7 := by
  intro n r _ h
  have hD := powBoundInProof_1869 h
  have hM := addLePow_122 h
  have hR := inlInrLePow_2 h
  have hr : r ≤ n + 2 := by omega
  have hn : n ≤ n + 2 := by omega
  have hN : 1 ≤ n + 2 := by omega
  unfold factorialMvPolynomial
  constructor
  · unfold inlInr_57
    calc r * (n * r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n)
        ≤ (n + 2) * ((n + 2) * (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n)) := by
          gcongr
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 3) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)
  · have h2 : 2 * n * (n + 1) ≤ (n + 2) ^ 3 :=
      calc 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
        _ = (n + 2) ^ 3 := by ring
    have hX : 1 ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := Nat.one_le_pow _ _ (by omega)
    have coefficientNormInProof : inlInr_15 r n * (r * (natDegreeSupport r n + 1)) ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc inlInr_15 r n * (r * (natDegreeSupport r n + 1))
          ≤ (n + 2) ^ ((2 * n + 3) * n) * ((n + 2) * (n + 2) ^ (2 * n + 3)) := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    have hT2Impl : r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1)) ≤
        (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1))
          ≤ (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n) * (n + 2) ^ 3 := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    calc r * (inlInr_15 r n * (r * (natDegreeSupport r n + 1)) + r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1)) + 1)
        ≤ (n + 2) * ((n + 2) * (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4)) := by
          gcongr
          nlinarith
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 6) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
