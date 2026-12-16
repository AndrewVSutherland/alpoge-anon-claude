module
public import P.LogMeasureWeights.InterlacedWeightRecursion.ValueNonnegMaxBoundLe

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.SpaceIsCompactCondition

open scoped BigOperators

variable {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace AddOneNeZeroMinEqRightTheory

theorem maxIdentity_36 (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) : max (a' e al primrecGtUnpair_2 ω n 0 - polynomialMvPolynomial e) 0 = minInProof e al primrecGtUnpair_2 ω n 0 := by
  have hq := valueNonneg_172 h 0
  have hw := h.hValueNonneg_9 0
  have he := h.addLeLog
  have hg := le_max_right (gam al primrecGtUnpair_2) 0
  have hT0Impl : T e al primrecGtUnpair_2 ω 0 = min ((1 - max (gam al primrecGtUnpair_2) 0) / 2) (ω 0 + 1 - polynomialMvPolynomial e) := by
    rw [← minEqMax]
    rfl
  unfold minInProof p rankLeMinpoly mvPolynomialBound_3 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.prevImpl_2
  rw [if_pos rfl, hT0Impl]
  unfold a' polynomialMvPolynomial
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al primrecGtUnpair_2 ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (gam al primrecGtUnpair_2) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (gam al primrecGtUnpair_2) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (gam al primrecGtUnpair_2) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (gam al primrecGtUnpair_2) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (gam al primrecGtUnpair_2) 0 + ω 0) / 2 - e)]
    ring

theorem gamEqAdd (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hb : toNNRealInProof_4 e ω i < mvPolynomialBound_3 e al primrecGtUnpair_2 ω i) :
    0 < gam al primrecGtUnpair_2 ∧ T e al primrecGtUnpair_2 ω i = 1 - al + primrecGtUnpair_2 := by
  have hY : 0 ≤ toNNRealInProof_4 e ω i := le_max_right _ _
  have hX : 0 < (MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i + ω i) / 2 - e := by
    have h1 : 0 < mvPolynomialBound_3 e al primrecGtUnpair_2 ω i := hY.trans_lt hb
    unfold mvPolynomialBound_3 MaxLeMaxAntitoneTheory.toNNRealInProof_2 at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i + ω i := by linarith
  have he := h.valuePos
  have hg : 0 < gam al primrecGtUnpair_2 := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.hMaxBound j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.matrixEqZero_23 _ (Nat.le_add_left i₀ j)).le)
        (h.hValueNonneg_9 j)
    have hp : MaxLeMaxAntitoneTheory.prevImpl_2 (gam al primrecGtUnpair_2) ω i = 0 := by
      unfold MaxLeMaxAntitoneTheory.prevImpl_2
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have hstar : minInProof_5 al primrecGtUnpair_2 = 1 - al + primrecGtUnpair_2 := by
    rw [minEqMax, max_eq_left hg.le]
    unfold gam
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - gam al primrecGtUnpair_2 / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold MaxLeMaxAntitoneTheory.prevImpl_2 at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold MaxLeMaxAntitoneTheory.prevImpl_2 at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.subringIdentityIdentity_3 (Nat.zero_le j)
      have := h.subringIdentityIdentity_3 (Nat.zero_le (j + 1))
      linarith
  have hT0Impl : T e al primrecGtUnpair_2 ω 0 = 1 - al + primrecGtUnpair_2 := by
    have h1 : minInProof_5 al primrecGtUnpair_2 ≤ ω 0 + 1 - polynomialMvPolynomial e := by
      rw [hstar]
      unfold gam at h0
      unfold polynomialMvPolynomial
      linarith
    simp only [T]
    rw [min_eq_left h1, hstar]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold MaxLeMaxAntitoneTheory.prevImpl_2 at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.subringIdentityIdentity_3 (show l ≤ j by omega)
    have := h.subringIdentityIdentity_3 (show l + 1 ≤ j + 1 by omega)
    linarith
  have hallImpl : ∀ l, l ≤ i → T e al primrecGtUnpair_2 ω l = 1 - al + primrecGtUnpair_2 := by
    intro l
    induction l with
    | zero => exact fun _ => hT0Impl
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al primrecGtUnpair_2 ω l ≤ T e al primrecGtUnpair_2 ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + primrecGtUnpair_2 := by
        have := h.coeffGtLePow
        have := h.hValuePos_14
        linarith
      rw [addEqMax h l, min_eq_left h1, hc, max_eq_right h2]
  exact hallImpl i le_rfl

theorem matrixIdentity_231 (i : ℕ) :
    d e al primrecGtUnpair_2 ω n i = rankLeMinpoly e al primrecGtUnpair_2 ω i + 2 * zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i + (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i) := by
  unfold d minInProof toNNRealInProof_9 p
  ring

theorem addIdentity_654 {T κ τ Δ al primrecGtUnpair_2 g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - primrecGtUnpair_2 < T ∧ κ = T) ∨ (T ≤ al - primrecGtUnpair_2 ∧ κ = min T primrecGtUnpair_2))
    (hValueNonneg_26 : 0 ≤ Δ) (hGBound_6 : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * primrecGtUnpair_2) 0)
    (hT : T ≤ 1 - al + primrecGtUnpair_2) (hTEqAdd : 0 < Δ → T = 1 - al + primrecGtUnpair_2) (hd : τ + 2 * κ + Δ ≤ 1) (halImpl : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * primrecGtUnpair_2) 0 = τ + Δ ∧
      (0 < τ → κ = primrecGtUnpair_2 ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have inlInProof_57 : τ = 0 := by
      rw [hτ, hk]
      ring
    have hgzImpl : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have integerInProof_26 : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [inlInProof_57]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T primrecGtUnpair_2 with hPowEqPolynomial | hPowEqPolynomial
    · have hk' : κ = T := by rw [hk, min_eq_left hPowEqPolynomial]
      have inlInProof_57 : τ = 0 := by
        rw [hτ, hk']
        ring
      have hAddEqBy_190 : τ + 2 * κ + Δ ≤ al := by
        rcases hValueNonneg_26.lt_or_eq with hp | hz
        · have := hTEqAdd hp
          linarith
        · rw [inlInProof_57, hk', ← hz]
          linarith
      rw [min_eq_left hAddEqBy_190]
      refine ⟨?_, fun ht => absurd ht (by rw [inlInProof_57]; exact lt_irrefl 0)⟩
      rcases hValueNonneg_26.lt_or_eq with hp | hz
      · have := hTEqAdd hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = primrecGtUnpair_2 := by rw [hk, min_eq_right hPowEqPolynomial.le]
      have hAddEqBy_190 : τ + 2 * κ + Δ  ≤ al := by
        rcases hValueNonneg_26.lt_or_eq with hp | hz
        · have h1 := hTEqAdd hp
          have h2 : g = 2 * al      - 1 - 2 * primrecGtUnpair_2 := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left hAddEqBy_190]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', hAddEqBy_190⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem zModLeSqrt (h : OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (i : ℕ) (hd : d e al primrecGtUnpair_2 ω n i ≤ 1) :
    max (2 * min (d e al primrecGtUnpair_2 ω n i) al - d e al primrecGtUnpair_2 ω n i - 2 * primrecGtUnpair_2) 0 =
        rankLeMinpoly e al primrecGtUnpair_2 ω i + (mvPolynomialBound_3 e al primrecGtUnpair_2 ω i - toNNRealInProof_4 e ω i) ∧
      (0 < rankLeMinpoly e al primrecGtUnpair_2 ω i → zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i = primrecGtUnpair_2 ∧ d e al primrecGtUnpair_2 ω n i ≤ al) := by
  rw [matrixIdentity_231] at hd ⊢
  have hκ : (al - primrecGtUnpair_2 < T e al primrecGtUnpair_2 ω i ∧ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i = T e al primrecGtUnpair_2 ω i) ∨
      (T e al primrecGtUnpair_2 ω i ≤ al - primrecGtUnpair_2 ∧ zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i = min (T e al primrecGtUnpair_2 ω i) primrecGtUnpair_2) := by
    unfold zilberPinkHeightsIdentity
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al primrecGtUnpair_2 ω i ≤ 1 - al + primrecGtUnpair_2 := by
    have := maxBound h i
    have := le_max_left (gam al primrecGtUnpair_2) 0
    unfold gam at *
    linarith
  exact addIdentity_654 rfl hκ (sub_nonneg.mpr (addBound_79 h i).1) (subLeMax_2 h i).1 rfl hT
    (fun hp => (gamEqAdd h i (by linarith)).2) hd h.coeffGtLePow

end AddOneNeZeroMinEqRightTheory

end ZeroFreeHalfPlane.SpaceIsCompactCondition
