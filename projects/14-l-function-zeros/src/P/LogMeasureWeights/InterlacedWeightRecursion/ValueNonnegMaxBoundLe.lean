module
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeIdentity

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.SpaceIsCompactCondition

open scoped BigOperators

variable {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace AddOneNeZeroMinEqRightTheory

theorem minEqMax : minInProof_5 al primrecGtUnpair_2 = (1 - max (gam al primrecGtUnpair_2) 0) / 2 := by
  unfold minInProof_5 gam
  rcases le_total (2 * al - 1 - 2 * primrecGtUnpair_2) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + primrecGtUnpair_2 := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + primrecGtUnpair_2 ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem valueNonneg_105 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : 0 ≤ T e al primrecGtUnpair_2 ω i := by
  cases i with
  | zero =>
    have h1 := h.coeffGtLePow
    have h2 := h.hValuePos_14
    have h3 := h.hValueNonneg_9 0
    have h4 := h.addLeLog
    simp only [T, minInProof_5, polynomialMvPolynomial]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem maxBound (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : T e al primrecGtUnpair_2 ω i ≤ (1 - max (gam al primrecGtUnpair_2) 0) / 2 := by
  rw [← minEqMax]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((valueNonneg_105 h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem addEqMax (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    T e al primrecGtUnpair_2 ω (i + 1) = max 0 (min (T e al primrecGtUnpair_2 ω i) (T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := maxBound h i
  have hs := h.hMaxBound i
  have key : min (T e al primrecGtUnpair_2 ω i) (T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - polynomialMvPolynomial e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold polynomialMvPolynomial at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem addBound_300 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : T e al primrecGtUnpair_2 ω (i + 1) ≤ T e al primrecGtUnpair_2 ω i := by
  rw [addEqMax h]
  exact max_le (valueNonneg_105 h i) (min_le_left _ _)

theorem valueNonneg_209 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    0 ≤ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i ∧ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i ≤ T e al primrecGtUnpair_2 ω i := by
  have h0 := valueNonneg_105 h i
  unfold zilberPinkHeightsIdentity
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.hValuePos_14.le, min_le_left _ _⟩

theorem valueEqZero_1445 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) {i : ℕ} (hi : T e al primrecGtUnpair_2 ω i = 0) : zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i = 0 := by
  have := valueNonneg_209 h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem addBound_130 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    q e al primrecGtUnpair_2 ω n i = zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i + T e al primrecGtUnpair_2 ω (i + 1) + q e al primrecGtUnpair_2 ω n (i + 1) := by
  unfold q
  by_cases hinImpl : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, hinImpl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al primrecGtUnpair_2 ω (i + 1) = 0 := (valueEqZero_114 h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, valueEqZero_1445 h hT]
    ring

theorem valueNonneg_172 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : 0 ≤ q e al primrecGtUnpair_2 ω n i := by
  unfold q
  exact add_nonneg (valueNonneg_209 h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (valueNonneg_105 h l) (valueNonneg_209 h l).1)

theorem valueEqZero_629 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) {j : ℕ} (hj : T e al primrecGtUnpair_2 ω j = 0) : q e al primrecGtUnpair_2 ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al primrecGtUnpair_2 ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (addBound_300 h) hl).trans hj.le) (valueNonneg_105 h l)
  unfold q
  rw [valueEqZero_1445 h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, valueEqZero_1445 h (hz l hl.1.le), add_zero], add_zero]

theorem addEqRange (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    eNNRealLeBall e al primrecGtUnpair_2 ω n i = q e al primrecGtUnpair_2 ω n (i + 1) + T e al primrecGtUnpair_2 ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al primrecGtUnpair_2 ω i - T e al primrecGtUnpair_2 ω (i + 1)) / 2 := by
  unfold eNNRealLeBall a' c' p rankLeMinpoly
  rw [addBound_130 h i]
  ring

theorem addBound_732 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : c' e al primrecGtUnpair_2 ω n i ≤ a' e al primrecGtUnpair_2 ω n (i + 1) := by
  have hT := maxBound h i
  have hT' := maxBound h (i + 1)
  have hs := h.hMaxBound i
  unfold a' c' p rankLeMinpoly
  rw [addBound_130 h i]
  linarith

theorem spanUnivIdentity_10 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : spanUniv_5 e al primrecGtUnpair_2 ω n i = eNNRealLeBall e al primrecGtUnpair_2 ω n i := by
  have := addBound_732 h i
  have hle : c' e al primrecGtUnpair_2 ω n i ≤ eNNRealLeBall e al primrecGtUnpair_2 ω n i := by
    unfold eNNRealLeBall
    linarith
  unfold spanUniv_5
  exact max_eq_right hle

theorem minBound_2 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : minInProof_2 e al primrecGtUnpair_2 ω n (i + 1) = eNNRealLeBall e al primrecGtUnpair_2 ω n i := by
  have := addBound_732 h i
  have hle : eNNRealLeBall e al primrecGtUnpair_2 ω n i ≤ a' e al primrecGtUnpair_2 ω n (i + 1) := by
    unfold eNNRealLeBall
    linarith
  simp only [minInProof_2]
  exact min_eq_right hle

theorem maxIdentity_52 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) :
    max (eNNRealLeBall e al primrecGtUnpair_2 ω n i - polynomialMvPolynomial e) 0 = toNNRealInProof_9 e al primrecGtUnpair_2 ω n i := by
  have hsucc := addEqMax h i
  have h0 := valueNonneg_105 h i
  have hq1Impl := valueNonneg_172 h (i + 1)
  rw [addEqRange h i]
  unfold toNNRealInProof_9 toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_3 polynomialMvPolynomial
  rw [addBound_130 h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al primrecGtUnpair_2 ω (i + 1) = T e al primrecGtUnpair_2 ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al primrecGtUnpair_2 ω i ≤ T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al primrecGtUnpair_2 ω (i + 1) = T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al primrecGtUnpair_2 ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al primrecGtUnpair_2 ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al primrecGtUnpair_2 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al primrecGtUnpair_2 ω i),
          max_eq_left ht.le]
      rw [hT, valueEqZero_629 h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem addLeMax_7 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : minInProof e al primrecGtUnpair_2 ω n (i + 1) = toNNRealInProof_9 e al primrecGtUnpair_2 ω n i := by
  unfold minInProof toNNRealInProof_9 p rankLeMinpoly mvPolynomialBound_3 toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_3 MaxLeMaxAntitoneTheory.prevImpl_2
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, addBound_130 h i]
  ring

theorem valueNonnegAddBoundLe (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : 1 / 2 ≤ eNNRealLeBall e al primrecGtUnpair_2 ω n i := by
  rw [addEqRange h i]
  have := valueNonneg_172 h (i + 1)
  have := valueNonneg_105 h (i + 1)
  have := addBound_300 h i
  have := h.hValueNonneg_9 i
  have := h.hValueNonneg_9 (i + 1)
  linarith

theorem addBound_306 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) : eNNRealLeBall e al primrecGtUnpair_2 ω n (i + 1) ≤ eNNRealLeBall e al primrecGtUnpair_2 ω n i := by
  rw [addEqRange h i, addEqRange h (i + 1), addBound_130 h (i + 1)]
  have := (valueNonneg_209 h (i + 1)).1
  have := valueNonneg_105 h i
  have := valueNonneg_105 h (i + 1 + 1)
  have := h.subringIdentityIdentity_3 (show i ≤ i + 1 + 1 by omega)
  linarith

theorem valueNonnegMaxBoundLe (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) : eNNRealLeBall e al primrecGtUnpair_2 ω n 0 ≤ a' e al primrecGtUnpair_2 ω n 0 := by
  have := (valueNonneg_209 h 0).1
  have := valueNonneg_105 h (0 + 1)
  have := maxBound h 0
  have := le_max_right (gam al primrecGtUnpair_2) 0
  have := h.subringIdentityIdentity_3 (Nat.zero_le (0 + 1))
  unfold eNNRealLeBall a' c' p rankLeMinpoly
  rw [addBound_130 h 0]
  linarith

end AddOneNeZeroMinEqRightTheory

end ZeroFreeHalfPlane.SpaceIsCompactCondition
