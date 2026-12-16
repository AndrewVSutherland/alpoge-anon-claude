import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition2

section

namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage

namespace ArithmeticVariantsCondition_3

theorem spanBound_2 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem xLePow_9 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem powBoundInProof_45 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using spanBound_2 hB hk

theorem cardLeAnalyticAt {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have e3Impl : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem powBoundInProof_377 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cardLeAnalyticAt h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem powBoundInProof_479 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithmeticVariants_3 N s' W ≤ B ^ (6 * a + 4) := by
  unfold arithmeticVariants_3
  have hB1 : 1 ≤ B := by omega
  have hPowEqPowBound_12 : 2 * W + 1 ≤ B ^ 4 := by have := powBoundInProof_377 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hPowEqPowBound_12 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := spanBound_2 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := spanBound_2 hB1 (by omega)
  have h6Impl : 6 ≤ B ^ 3 := xLePow_9 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6Impl h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem powBoundInProof_491 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithmeticVariants_5 N s' W ≤ B ^ (6 * a + 10) := by
  unfold arithmeticVariants_5
  have hc := powBoundInProof_479 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : arithmeticVariants_3 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have expInProof_148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ expInProof_148
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem sizeLeTower_2 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticAbelianHeights_6 N W D l' ≤ B ^ 8 := by
  unfold arithmeticAbelianHeights_6
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cardLeAnalyticAt hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := powBoundInProof_377 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem powBoundInProof_456 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : arithmeticVariants_2 N g ≤
    B ^ 3 := by
  unfold arithmeticVariants_2
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem powBoundInProof_366 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants N g W D l' ≤ B ^ 12 := by
  unfold arithmeticVariants
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsImpl := powBoundInProof_456 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have coreCondition_54 : B ^ 3 ≤ B ^ 8 := spanBound_2 hB1 (by norm_num)
  have pointsInProof_14 : B ^ 2 ≤ B ^ 8 := spanBound_2 hB1 (by norm_num)
  have zMod_269 : 4 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have expInProof_148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ expInProof_148
    _ = B ^ 12 := by ring

theorem powBoundInProof_486 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants_4 N g W D l' ≤ B ^ 23 := by
  unfold arithmeticVariants_4
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsImpl := powBoundInProof_456 hB hN
  have coreCondition_54 : B ^ 3 ≤ B ^ 8 := spanBound_2 hB1 (by norm_num)
  have zMod_269 : 3 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have h1 : arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : arithmeticVariants_2 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := powBoundInProof_45 hB1 (by norm_num : 1 ≤ 3)
    omega
  have hPowEqPowLePowRight_10 : 600 ≤ B ^ 10 := xLePow_9 10 (by omega) (by norm_num)
  calc 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ hPowEqPowLePowRight_10
    _ = B ^ 23 := by ring

end ArithmeticVariantsCondition_3

open ArithmeticVariantsCondition_3 in
theorem unfoldHBdef : ArithmeticVariantsCondition_3 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold arithmeticVariants_6 arithmeticInProof
  obtain ⟨B, hBdefImpl⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBdefImpl]
  have hB : a + g + 2 ≤ B := hBdefImpl.le
  have hALeB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hvc := powBoundInProof_491 hALeB hN hs hW
  have hvs := powBoundInProof_486 hB hN hW hD hl
  have elimSym_2 := powBoundInProof_366 hB hN hW hD hl
  have hcc := powBoundInProof_479 hALeB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h8Impl : 8 ≤ B ^ 3 := xLePow_9 3 hB2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := spanBound_2 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := spanBound_2 hB1 (by omega)
    omega
  · exact hvs.trans (spanBound_2 hB1 (by omega))
  ·
    have h1 : arithmeticVariants N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h8Impl
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBound_2 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := spanBound_2 hB1 (by omega)
    have := hpos 2
    calc arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h8Impl
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBound_2 hB1 (by omega)
  ·
    have hc := cardLeAnalyticAt hALeB
    have ht := powBoundInProof_377 hALeB
    have hW3 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := xLePow_9 2 hB2 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hW3) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := spanBound_2 hB1 (by omega)
  ·
    exact spanBound_2 hB1 (by nlinarith)

end ExplicitBounds.NumberFieldAbc.ChartSizes
