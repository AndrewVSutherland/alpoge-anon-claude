module
public import P.LogMeasureWeights.InterlacedWeightRecursion.OrderReductionHypotheses

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.SpaceIsCompactCondition

open scoped BigOperators

variable {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem maxIdentity_229 (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem maxBound_174 (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem addLeN_3 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.valuePos
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.hNBound]
  exact_mod_cast this

theorem minIdentity : T e al primrecGtUnpair_2 ω 0 = min (minInProof_5 al primrecGtUnpair_2) (ω 0 + 1 - polynomialMvPolynomial e) := rfl

theorem addEqMax (i : ℕ) : T e al primrecGtUnpair_2 ω (i + 1) =
    max 0 (min (min (T e al primrecGtUnpair_2 ω i) (ω (i + 1) + 1 - polynomialMvPolynomial e)) (T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem minLeLeftLe : minInProof_5 al primrecGtUnpair_2 ≤ 1 / 2 := min_le_left _ _

theorem valueNonneg_105 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : 0 ≤ T e al primrecGtUnpair_2 ω i := by
  cases i with
  | zero =>
    rw [minIdentity]
    refine le_min ?_ ?_
    · unfold minInProof_5; exact le_min (by norm_num) (by linarith [h.coeffGtLePow, h.hValuePos_14])
    · unfold polynomialMvPolynomial; linarith [h.hValueNonneg_9 0, h.addLeLog]
  | succ i => rw [addEqMax]; exact le_max_left _ _

theorem addBound_300 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : T e al primrecGtUnpair_2 ω (i + 1) ≤ T e al primrecGtUnpair_2 ω i := by
  rw [addEqMax]; exact max_le (valueNonneg_105 h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem minIdentityMinLeLeftLe (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : T e al primrecGtUnpair_2 ω i ≤ minInProof_5 al primrecGtUnpair_2 := by
  induction i with
  | zero => rw [minIdentity]; exact min_le_left _ _
  | succ i ih => exact (addBound_300 h i).trans ih

theorem addLeMax_44 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (k : ℕ) :
    T e al primrecGtUnpair_2 ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (minIdentityMinLeLeftLe h _).trans (minLeLeftLe.trans (le_max_right _ _))
  | succ k ih =>
    have hz1Impl : ω (i₀ + k + 1) = 0 := h.matrixEqZero_23 _ (by omega)
    have hz0Impl : ω (i₀ + k) = 0 := h.matrixEqZero_23 _ (by omega)
    have h1 : T e al primrecGtUnpair_2 ω (i₀ + k + 1) ≤ max 0 (T e al primrecGtUnpair_2 ω (i₀ + k) - 2 * e) := by
      rw [addEqMax, hz1Impl, hz0Impl]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al primrecGtUnpair_2 ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.valuePos, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem valueEqZero_1137 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al primrecGtUnpair_2 ω i = 0 := by
  have he := h.valuePos
  have hn3 := addLeN_3 h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.hNBound]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := addLeMax_44 h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (valueNonneg_105 h _)

theorem valueNonneg_23 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : 0 ≤ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i := by
  unfold zilberPinkHeightsIdentity
  split_ifs
  · exact valueNonneg_105 h i
  · exact le_min (valueNonneg_105 h i) h.hValuePos_14.le

theorem unfoldLeRflLe_6 (i : ℕ) : zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i ≤ T e al primrecGtUnpair_2 ω i := by
  unfold zilberPinkHeightsIdentity
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem addIdentity_1160 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    q e al primrecGtUnpair_2 ω n i = zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i + T e al primrecGtUnpair_2 ω (i + 1) + q e al primrecGtUnpair_2 ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al primrecGtUnpair_2 ω (i + 1) = 0 := valueEqZero_1137 h _ (by omega)
    have hk1Impl : zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω (i + 1) ≤ T e al primrecGtUnpair_2 ω (i + 1) := unfoldLeRflLe_6 _
    have hk : zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω (i + 1) = 0 := le_antisymm (by linarith) (valueNonneg_23 h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem addLePrev_2 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i ∧ ω i ≤ MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i ∧
      MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i - ω i ≤ max (gam al primrecGtUnpair_2) 0 := by
  unfold MaxLeMaxAntitoneTheory.prevImpl_2
  split_ifs with hi
  · subst hi
    have h01Impl := h.subringIdentityIdentity_3 (Nat.zero_le (0 + 1))
    have hm := le_max_right (gam al primrecGtUnpair_2) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.subringIdentityIdentity_3 (by omega), h.subringIdentityIdentity_3 (by omega), ?_⟩
    have hs := h.hMaxBound (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem addIdentity_1020 (i : ℕ) : mvPolynomialBound_3 e al primrecGtUnpair_2 ω (i + 1) = toNNRealInProof_4 e ω i := by
  simp [mvPolynomialBound_3, toNNRealInProof_4, MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.toNNRealInProof_3, MaxLeMaxAntitoneTheory.prevImpl_2]

theorem valueEqZero_1492 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (hg : gam al primrecGtUnpair_2 < 0) (i : ℕ) : ω i = 0 := by
  have hstepImpl : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.hMaxBound j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hstepImpl (i + k))
  have h1 := hk i₀
  rw [h.matrixEqZero_23 (i + i₀) (by omega)] at h1
  linarith [h.hValueNonneg_9 i]

theorem valueEqZero_114 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) :
    Antitone (T e al primrecGtUnpair_2 ω) ∧ ∀ i, n - 1 ≤ i → T e al primrecGtUnpair_2 ω i = 0 :=
  ⟨antitone_nat_of_succ_le (addBound_300 h), fun i hi => valueEqZero_1137 h i hi⟩

theorem cardLePow_2 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : rankLeMinpoly e al primrecGtUnpair_2 ω i ≤ 1 - al := by
  have hT := minIdentityMinLeLeftLe h i
  have hs : minInProof_5 al primrecGtUnpair_2 ≤ 1 - al + primrecGtUnpair_2 := min_le_right _ _
  have halImpl := h.coeffGtLePow
  unfold rankLeMinpoly zilberPinkHeightsIdentity
  split_ifs with hc
  · linarith
  · rcases le_total (T e al primrecGtUnpair_2 ω i) primrecGtUnpair_2 with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem addBound_79 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    toNNRealInProof_4 e ω i ≤ mvPolynomialBound_3 e al primrecGtUnpair_2 ω i ∧ mvPolynomialBound_3 e al primrecGtUnpair_2 ω (i + 1) ≤ toNNRealInProof_4 e ω i := by
  refine ⟨?_, (addIdentity_1020 i).le⟩
  have h1 := (addLePrev_2 h i).1
  unfold mvPolynomialBound_3 toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_3
  exact max_le_max (by linarith) le_rfl

theorem subLeMax_2 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i ≤ max (gam al primrecGtUnpair_2) 0 ∧ max (gam al primrecGtUnpair_2) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold gam; linarith [h.coeffGtLePow, h.hValuePos_14]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := addLePrev_2 h i
  have hs := h.hMaxBound i
  have hm := le_max_right (gam al primrecGtUnpair_2) 0
  unfold mvPolynomialBound_3 toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_3
  refine (maxBound_174 _ _).trans (max_le ?_ hm)
  linarith

theorem addNonneg (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    0 ≤ q e al primrecGtUnpair_2 ω n i ∧ q e al primrecGtUnpair_2 ω n i ≤ p e al primrecGtUnpair_2 ω n i ∧ p e al primrecGtUnpair_2 ω n i ≤ n ∧
      p e al primrecGtUnpair_2 ω n (i + 1) ≤ q e al primrecGtUnpair_2 ω n i := by
  have realInProof_51 : ∀ l, 0 ≤ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l := valueNonneg_23 h
  have hkT : ∀ l, zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l ≤ T e al primrecGtUnpair_2 ω l := fun l => unfoldLeRflLe_6 l
  have hUnfoldIdentity : ∀ l, 0 ≤ rankLeMinpoly e al primrecGtUnpair_2 ω l := fun l => by unfold rankLeMinpoly; linarith [hkT l]
  have htT : ∀ l, rankLeMinpoly e al primrecGtUnpair_2 ω l ≤ T e al primrecGtUnpair_2 ω l := fun l => by unfold rankLeMinpoly; linarith [realInProof_51 l]
  have hq : ∀ l, 0 ≤ q e al primrecGtUnpair_2 ω n l := fun l =>
    add_nonneg (realInProof_51 l) (Finset.sum_nonneg fun m _ => add_nonneg (valueNonneg_105 h m) (realInProof_51 m))
  have hExpBound_9 : ∀ l, T e al primrecGtUnpair_2 ω l ≤ 1 / 2 := fun l => (minIdentityMinLeLeftLe h l).trans minLeLeftLe
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [hUnfoldIdentity i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l) 1
        (fun l _ => by linarith [hExpBound_9 l, hkT l])
      simpa using this
    have hn3 := addLeN_3 h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al primrecGtUnpair_2 ω n i = T e al primrecGtUnpair_2 ω i + ∑ l ∈ Finset.Ioo i n, (T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l) := by
      unfold p q rankLeMinpoly; ring
    rw [hp]; linarith [hExpBound_9 i]
  · show q e al primrecGtUnpair_2 ω n (i + 1) + rankLeMinpoly e al primrecGtUnpair_2 ω (i + 1) ≤ q e al primrecGtUnpair_2 ω n i
    rw [addIdentity_1160 h i]; linarith [htT (i + 1), realInProof_51 i]

theorem rangeIdentity_90 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * polynomialMvPolynomial e) * toNNRealInProof_4 e ω i +
        (ω i + al - primrecGtUnpair_2 - polynomialMvPolynomial e) * (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i)) =
      ∑ i ∈ Finset.range n, (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i ^ 2 + toNNRealInProof_4 e ω i ^ 2) := by
  have htermImpl : ∀ i, ((2 * ω i + 1 - 2 * polynomialMvPolynomial e) * toNNRealInProof_4 e ω i +
      (ω i + al - primrecGtUnpair_2 - polynomialMvPolynomial e) * (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i)) - (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i ^ 2 + toNNRealInProof_4 e ω i ^ 2) =
      mvPolynomialBound_3 e al primrecGtUnpair_2 ω (i + 1) * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω (i + 1) - ω (i + 1)) / 2 - gam al primrecGtUnpair_2 / 2) -
      mvPolynomialBound_3 e al primrecGtUnpair_2 ω i * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i - ω i) / 2 - gam al primrecGtUnpair_2 / 2) := by
    intro i
    have hp : MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω (i + 1) = ω i := by simp [MaxLeMaxAntitoneTheory.prevImpl_2]
    have hx2 : mvPolynomialBound_3 e al primrecGtUnpair_2 ω i ^ 2 = mvPolynomialBound_3 e al primrecGtUnpair_2 ω i * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i + ω i) / 2 - e) := maxIdentity_229 _
    have hy2 : toNNRealInProof_4 e ω i ^ 2 = toNNRealInProof_4 e ω i * ((ω i + ω (i + 1)) / 2 - e) := maxIdentity_229 _
    rw [hp, hx2, hy2, addIdentity_1020]
    unfold polynomialMvPolynomial gam; ring
  have hF0 : mvPolynomialBound_3 e al primrecGtUnpair_2 ω 0 * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω 0 - ω 0) / 2 - gam al primrecGtUnpair_2 / 2) = 0 := by
    rcases le_or_gt 0 (gam al primrecGtUnpair_2) with hg | hg
    · have hp0 : MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω 0 = ω 0 + gam al primrecGtUnpair_2 := by simp [MaxLeMaxAntitoneTheory.prevImpl_2, max_eq_left hg]
      rw [hp0]; ring
    · have hb : mvPolynomialBound_3 e al primrecGtUnpair_2 ω 0 = 0 := by
        have hz := valueEqZero_1492 h hg
        unfold mvPolynomialBound_3 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.prevImpl_2
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.valuePos])
      rw [hb, zero_mul]
  have hFn : mvPolynomialBound_3 e al primrecGtUnpair_2 ω n * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω n - ω n) / 2 - gam al primrecGtUnpair_2 / 2) = 0 := by
    have hn := addLeN_3 h
    have hb : mvPolynomialBound_3 e al primrecGtUnpair_2 ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [addIdentity_1020]
      unfold toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_3
      rw [h.matrixEqZero_23 m (by omega), h.matrixEqZero_23 (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.valuePos])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * polynomialMvPolynomial e) * toNNRealInProof_4 e ω i +
      (ω i + al - primrecGtUnpair_2 - polynomialMvPolynomial e) * (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i)) - (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i ^ 2 + toNNRealInProof_4 e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => htermImpl i),
      Finset.sum_range_sub (fun i => mvPolynomialBound_3 e al primrecGtUnpair_2 ω i * ((MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i - ω i) / 2 - gam al primrecGtUnpair_2 / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end ZeroFreeHalfPlane.SpaceIsCompactCondition
