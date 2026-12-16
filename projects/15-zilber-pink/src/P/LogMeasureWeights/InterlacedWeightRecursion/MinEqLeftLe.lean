module
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeIdentity
import P.LogMeasureWeights.InterlacedWeightRecursion.ZModLeSqrt

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.SpaceIsCompactCondition

open scoped BigOperators

variable {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem addBound_57 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ minInProof_2 e al primrecGtUnpair_2 ω n i ∧ 1 / 2 ≤ spanUniv_5 e al primrecGtUnpair_2 ω n i ∧ spanUniv_5 e al primrecGtUnpair_2 ω n i ≤ minInProof_2 e al primrecGtUnpair_2 ω n i ∧
      minInProof_2 e al primrecGtUnpair_2 ω n (i + 1) ≤ spanUniv_5 e al primrecGtUnpair_2 ω n i := by
  have hY : spanUniv_5 e al primrecGtUnpair_2 ω n i = eNNRealLeBall e al primrecGtUnpair_2 ω n i := AddOneNeZeroMinEqRightTheory.spanUnivIdentity_10 h i
  have hXY : spanUniv_5 e al primrecGtUnpair_2 ω n i ≤ minInProof_2 e al primrecGtUnpair_2 ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [minInProof_2]
      exact AddOneNeZeroMinEqRightTheory.valueNonnegMaxBoundLe h
    | succ j =>
      rw [AddOneNeZeroMinEqRightTheory.minBound_2 h j]
      exact AddOneNeZeroMinEqRightTheory.addBound_306 h j
  have hm := AddOneNeZeroMinEqRightTheory.valueNonnegAddBoundLe h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (AddOneNeZeroMinEqRightTheory.minBound_2 h i).le.trans hY.ge⟩

theorem valuePosEq (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) : minInProof_2 e al primrecGtUnpair_2 ω n n = 1 / 2 := by
  have hn := h.hNBound
  have he := h.valuePos
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al primrecGtUnpair_2 ω m = 0 := (valueEqZero_114 h).2 m (by omega)
  have hAddIdentity_323 : T e al primrecGtUnpair_2 ω (m + 1) = 0 := (valueEqZero_114 h).2 (m + 1) (by omega)
  rw [AddOneNeZeroMinEqRightTheory.minBound_2 h m, AddOneNeZeroMinEqRightTheory.addEqRange h m, hTm, hAddIdentity_323, AddOneNeZeroMinEqRightTheory.valueEqZero_629 h hAddIdentity_323, h.matrixEqZero_23 m (by omega),
    h.matrixEqZero_23 (m + 1) (by omega)]
  norm_num

theorem maxIdentity_5 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : i < n) :
    max (minInProof_2 e al primrecGtUnpair_2 ω n i - polynomialMvPolynomial e) 0 = minInProof e al primrecGtUnpair_2 ω n i ∧ max (spanUniv_5 e al primrecGtUnpair_2 ω n i - polynomialMvPolynomial e) 0 = toNNRealInProof_9 e al primrecGtUnpair_2 ω n i := by
  refine ⟨?_, by rw [AddOneNeZeroMinEqRightTheory.spanUnivIdentity_10 h i]; exact AddOneNeZeroMinEqRightTheory.maxIdentity_52 h i⟩
  cases i with
  | zero =>
    simp only [minInProof_2]
    exact AddOneNeZeroMinEqRightTheory.maxIdentity_36 h
  | succ j => rw [AddOneNeZeroMinEqRightTheory.minBound_2 h j, AddOneNeZeroMinEqRightTheory.maxIdentity_52 h j, AddOneNeZeroMinEqRightTheory.addLeMax_7 h j]

theorem kaehlerDifferentialMembership (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al primrecGtUnpair_2 ω n i ∧ d e al primrecGtUnpair_2 ω n i ≤ 1 := by
  rw [AddOneNeZeroMinEqRightTheory.matrixIdentity_231]
  have hk := AddOneNeZeroMinEqRightTheory.valueNonneg_209 h i
  have hT := AddOneNeZeroMinEqRightTheory.maxBound h i
  have hb := (addBound_79 h i).1
  have hs := (subLeMax_2 h i).1
  unfold rankLeMinpoly
  constructor <;> linarith

theorem maxEqAdd (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al primrecGtUnpair_2 ω n i) r - d e al primrecGtUnpair_2 ω n i - 2 * primrecGtUnpair_2) 0 =
      rankLeMinpoly e al primrecGtUnpair_2 ω i + mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i := by
  have hd := kaehlerDifferentialMembership h i hi
  have hminImpl : min (d e al primrecGtUnpair_2 ω n i) r = min (d e al primrecGtUnpair_2 ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have halImpl : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans halImpl.ge)).symm
  rw [hminImpl, (AddOneNeZeroMinEqRightTheory.zModLeSqrt h i hd.2).1]
  ring

theorem minEqLeftLe (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < rankLeMinpoly e al primrecGtUnpair_2 ω i) :
    zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i = primrecGtUnpair_2 ∧ d e al primrecGtUnpair_2 ω n i ≤ al :=
  (AddOneNeZeroMinEqRightTheory.zModLeSqrt h i (kaehlerDifferentialMembership h i hi).2).2 ht

end ZeroFreeHalfPlane.SpaceIsCompactCondition
