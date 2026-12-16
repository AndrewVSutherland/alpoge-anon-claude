module
public import P.LogMeasureWeights.InterlacedWeightRecursion.MinEqLeftLe
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.IooEqEmptyMeasurableSetLtTheory
open ZeroFreeHalfPlane.SpaceIsCompactCondition

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem addLeN_2 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.hNBound
  have h2 : 0 < 1 / (2 * e) := by have := H.valuePos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem minIdentity (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.T e x y w i = 0 :=
  (SpaceIsCompactCondition.valueEqZero_114 H).2 i (by omega)

theorem valueEqZero_460 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.zilberPinkHeightsIdentity e x y w i = 0 := by
  unfold SpaceIsCompactCondition.zilberPinkHeightsIdentity
  rw [minIdentity H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.hValuePos_14.le

theorem valueEqZero_59 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.q e x y w n i = 0 := by
  unfold SpaceIsCompactCondition.q
  rw [valueEqZero_460 H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem valueEqZero_224 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.p e x y w n i = 0 := by
  unfold SpaceIsCompactCondition.p SpaceIsCompactCondition.rankLeMinpoly
  rw [valueEqZero_59 H hi, valueEqZero_460 H hi, minIdentity H hi]
  norm_num

theorem toNNRealEqZero (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : MaxLeMaxAntitoneTheory.toNNRealInProof_2 γ e w i = 0 := by
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.prevImpl_2
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem toNNRealEqZero_2 (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : MaxLeMaxAntitoneTheory.toNNRealInProof_3 e w i = 0 := by
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_3
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem toNNRealBound_5 (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    MaxLeMaxAntitoneTheory.toNNRealInProof_2 γ e w (i + 1) ≤ MaxLeMaxAntitoneTheory.toNNRealInProof_2 γ e w i := by
  have h1 : MaxLeMaxAntitoneTheory.prevImpl_2 γ w (i + 1) = w i := by
    unfold MaxLeMaxAntitoneTheory.prevImpl_2
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ MaxLeMaxAntitoneTheory.prevImpl_2 γ w i := by
    unfold MaxLeMaxAntitoneTheory.prevImpl_2
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_2
  exact max_le_max (by linarith) le_rfl

theorem toNNRealBound_3 (hw : Antitone w) (i : ℕ) : MaxLeMaxAntitoneTheory.toNNRealInProof_3 e w (i + 1) ≤ MaxLeMaxAntitoneTheory.toNNRealInProof_3 e w i := by
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_3
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem toNNRealLeAdd (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    MaxLeMaxAntitoneTheory.toNNRealInProof_2 γ e w i ≤ S + 1 := by
  have h1 : MaxLeMaxAntitoneTheory.prevImpl_2 γ w i ≤ S + 1 := by
    unfold MaxLeMaxAntitoneTheory.prevImpl_2
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_2
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem toNNRealLeAdd_2 (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    MaxLeMaxAntitoneTheory.toNNRealInProof_3 e w i ≤ S + 1 := by
  unfold MaxLeMaxAntitoneTheory.toNNRealInProof_3
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem valueEqZero_735 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.mvPolynomialBound_3 e x y w i = 0 :=
  toNNRealEqZero _ H.valuePos H.matrixEqZero_23 (addLeN_2 H) hi

theorem valueEqZero_602 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.toNNRealInProof_4 e w i = 0 :=
  toNNRealEqZero_2 H.valuePos H.matrixEqZero_23 (addLeN_2 H) hi

theorem valueEqZero_254 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.minInProof e x y w n i = 0 := by
  unfold SpaceIsCompactCondition.minInProof
  rw [valueEqZero_224 H hi, valueEqZero_735 H hi, valueEqZero_460 H hi]
  norm_num

theorem valueEqZero_235 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : SpaceIsCompactCondition.toNNRealInProof_9 e x y w n i = 0 := by
  unfold SpaceIsCompactCondition.toNNRealInProof_9
  rw [valueEqZero_59 H hi, valueEqZero_602 H hi, valueEqZero_460 H hi]
  norm_num

theorem addBound_153 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    SpaceIsCompactCondition.p e x y w n (i + 1) ≤ SpaceIsCompactCondition.p e x y w n i :=
  (SpaceIsCompactCondition.addNonneg H i).2.2.2.trans (SpaceIsCompactCondition.addNonneg H i).2.1

theorem addBound_130 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    SpaceIsCompactCondition.q e x y w n (i + 1) ≤ SpaceIsCompactCondition.q e x y w n i :=
  (SpaceIsCompactCondition.addNonneg H (i + 1)).2.1.trans (SpaceIsCompactCondition.addNonneg H i).2.2.2

theorem minBound_2 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    SpaceIsCompactCondition.minInProof_2 e x y w n (i + 1) ≤ SpaceIsCompactCondition.minInProof_2 e x y w n i :=
  (SpaceIsCompactCondition.addBound_57 H i (by omega)).2.2.2.trans (SpaceIsCompactCondition.addBound_57 H i (by omega)).2.2.1

theorem spanUnivBound_3 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    SpaceIsCompactCondition.spanUniv_5 e x y w n (i + 1) ≤ SpaceIsCompactCondition.spanUniv_5 e x y w n i :=
  (SpaceIsCompactCondition.addBound_57 H (i + 1) hi).2.2.1.trans (SpaceIsCompactCondition.addBound_57 H i (by omega)).2.2.2

theorem addBound_334 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    SpaceIsCompactCondition.a' e x y w n i ≤ S + 1 + n := by
  have h := SpaceIsCompactCondition.addNonneg H i
  unfold SpaceIsCompactCondition.a'
  linarith [hS i]

theorem leRflSuccLe_2 (i : ℕ) : SpaceIsCompactCondition.minInProof_2 e x y w n i ≤ SpaceIsCompactCondition.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem addBound_186 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.hValueNonneg_9 0, hS 0]

theorem valueNonneg_164 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.hValueNonneg_9 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem addBound_321 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    SpaceIsCompactCondition.minInProof_2 e x y w n i ≤ S + 1 + n :=
  (leRflSuccLe_2 i).trans (addBound_334 H hS i)

theorem addLeMax_7 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    SpaceIsCompactCondition.minInProof e x y w n (i + 1) ≤ max (SpaceIsCompactCondition.minInProof e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (SpaceIsCompactCondition.maxIdentity_5 H (i + 1) hi).1, ← (SpaceIsCompactCondition.maxIdentity_5 H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (minBound_2 H hi) _) le_rfl)
  · rw [valueEqZero_254 H hi]
    exact le_max_right _ _

theorem addLeMax_13 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    SpaceIsCompactCondition.toNNRealInProof_9 e x y w n (i + 1) ≤ max (SpaceIsCompactCondition.toNNRealInProof_9 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (SpaceIsCompactCondition.maxIdentity_5 H (i + 1) hi).2, ← (SpaceIsCompactCondition.maxIdentity_5 H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (spanUnivBound_3 H hi) _) le_rfl)
  · rw [valueEqZero_235 H hi]
    exact le_max_right _ _

theorem addBound_169 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    SpaceIsCompactCondition.minInProof e x y w n i ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (SpaceIsCompactCondition.maxIdentity_5 H i hi).1]
    have h1 := addBound_321 H hS i
    unfold SpaceIsCompactCondition.polynomialMvPolynomial
    exact max_le (by linarith [H.valuePos]) (valueNonneg_164 H hS)
  · rw [valueEqZero_254 H hi]
    exact valueNonneg_164 H hS

theorem addBound_201 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    SpaceIsCompactCondition.toNNRealInProof_9 e x y w n i ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (SpaceIsCompactCondition.maxIdentity_5 H i hi).2]
    have h1 := addBound_321 H hS i
    have h2 := (SpaceIsCompactCondition.addBound_57 H i hi).2.2.1
    unfold SpaceIsCompactCondition.polynomialMvPolynomial
    exact max_le (by linarith [H.valuePos]) (valueNonneg_164 H hS)
  · rw [valueEqZero_235 H hi]
    exact valueNonneg_164 H hS

theorem addLeMax_11 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then SpaceIsCompactCondition.minInProof_2 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then SpaceIsCompactCondition.minInProof_2 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [minBound_2 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem addLeMax_10 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then SpaceIsCompactCondition.spanUniv_5 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then SpaceIsCompactCondition.spanUniv_5 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [spanUnivBound_3 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem addEqMvPolynomial (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then SpaceIsCompactCondition.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then SpaceIsCompactCondition.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold SpaceIsCompactCondition.c'
    exact le_max_of_le_left (by linarith [addBound_153 H i, H.subringIdentityIdentity_3 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem addLeMax_12 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then SpaceIsCompactCondition.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then SpaceIsCompactCondition.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold SpaceIsCompactCondition.a'
    exact le_max_of_le_left (by linarith [addBound_130 H i, H.subringIdentityIdentity_3 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem subLeAdd_6 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then SpaceIsCompactCondition.minInProof_2 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  split_ifs with hi
  · linarith [addBound_321 H hS i]
  · exact valueNonneg_164 H hS

theorem subLeAdd_5 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then SpaceIsCompactCondition.spanUniv_5 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  split_ifs with hi
  · linarith [addBound_321 H hS i, (SpaceIsCompactCondition.addBound_57 H i hi).2.2.1]
  · exact valueNonneg_164 H hS

theorem addBound_15 (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then SpaceIsCompactCondition.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  split_ifs with hi
  · unfold SpaceIsCompactCondition.c'
    linarith [hS i, (SpaceIsCompactCondition.addNonneg H i).2.2.1]
  · exact valueNonneg_164 H hS

theorem leSupMemUnivLe (H : SpaceIsCompactCondition.OrderReductionHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then SpaceIsCompactCondition.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := addBound_186 H hS
  split_ifs with hi
  · exact addBound_334 H hS i
  · exact valueNonneg_164 H hS

end Point

end ZeroFreeHalfPlane.IooEqEmptyMeasurableSetLtTheory
