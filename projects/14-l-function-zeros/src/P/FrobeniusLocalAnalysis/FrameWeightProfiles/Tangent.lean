module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MaxIdentity

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.StarCondition

def rangeInProof_59 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def matrixGt_2 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((rangeInProof_59 f (i + 1) - max j (rangeInProof_59 f i) : ℕ) : ℝ)

def matrixGtRange_2 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + (rangeInProof_59 f (i + 1) : ℝ) * μ i

def tangentImpl (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem rangeIdentity_119 (i : ℕ) : rangeInProof_59 f (i + 1) = rangeInProof_59 f i + f i := Finset.sum_range_succ _ _

theorem monotoneRange_4 : Monotone (rangeInProof_59 f) :=
  monotone_nat_of_le_succ fun n => by rw [rangeIdentity_119]; omega

theorem existsAlgebraMapMinor {n k : ℕ} (hk : k < rangeInProof_59 f n) : ∃ i < n, rangeInProof_59 f i ≤ k ∧ k < rangeInProof_59 f (i + 1) := by
  induction n with
  | zero => simp [rangeInProof_59] at hk
  | succ n ih =>
    by_cases hk' : k < rangeInProof_59 f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem maxIdentity_283 (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem matrixGtEqRange (j : ℕ) :
    matrixGt_2 h f μ j - matrixGt_2 h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if rangeInProof_59 f k ≤ j ∧ j < rangeInProof_59 f (k + 1) then 1 else 0) := by
  unfold matrixGt_2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [maxIdentity_283 (rangeInProof_59 f k) (rangeInProof_59 f (k + 1)) j]
  push_cast; ring

theorem matrixGtIdentity_6 {i j : ℕ} (hi : i < h) (hj : rangeInProof_59 f i ≤ j) (hj' : j < rangeInProof_59 f (i + 1)) :
    matrixGt_2 h f μ j - matrixGt_2 h f μ (j + 1) = μ i := by
  rw [matrixGtEqRange, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := monotoneRange_4 (f := f) (show k + 1 ≤ i by omega); omega
    · have := monotoneRange_4 (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem matrixGtEqZero {j : ℕ} (hj : rangeInProof_59 f h ≤ j) : matrixGt_2 h f μ j = 0 := by
  unfold matrixGt_2
  refine Finset.sum_eq_zero fun i hi => ?_
  have := monotoneRange_4 (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem matrixGtIdentity_2 : matrixGt_2 h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold matrixGt_2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), rangeIdentity_119, Nat.add_sub_cancel_left]
  ring

theorem matrixGtNonneg (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ matrixGt_2 h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem antitoneMatrixGt (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (matrixGt_2 h f μ) := by
  intro a b hab
  unfold matrixGt_2
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem matrixGtBound (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    matrixGt_2 h f μ k - matrixGt_2 h f μ (k + 1) ≤ matrixGt_2 h f μ j - matrixGt_2 h f μ (j + 1) := by
  by_cases hk : rangeInProof_59 f h ≤ k
  · rw [matrixGtEqZero hk, matrixGtEqZero (show rangeInProof_59 f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (antitoneMatrixGt hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := existsAlgebraMapMinor hk
    obtain ⟨a, ha, ha1Impl, ha2Impl⟩ := existsAlgebraMapMinor (lt_of_le_of_lt hjk hk)
    rw [matrixGtIdentity_6 hb hb1 hb2, matrixGtIdentity_6 ha ha1Impl ha2Impl]
    apply hanti a b _ hb
    by_contra hc
    have := monotoneRange_4 (f := f) (show b + 1 ≤ a by omega)
    omega

theorem matrixGtLeRange (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    matrixGt_2 h f μ j ≤ (rangeInProof_59 f h : ℝ) * μ 0 := by
  calc matrixGt_2 h f μ j ≤ matrixGt_2 h f μ 0 := antitoneMatrixGt hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := matrixGtIdentity_2
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (rangeInProof_59 f h : ℝ) * μ 0 := by unfold rangeInProof_59; rw [Nat.cast_sum, Finset.sum_mul]

theorem matrixGtEqMul {i j : ℕ} (hi : i < h) (hj : rangeInProof_59 f i ≤ j) (hj' : j ≤ rangeInProof_59 f (i + 1)) :
    matrixGt_2 h f μ j = matrixGtRange_2 h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = rangeInProof_59 f (i + 1) → rangeInProof_59 f i ≤ j →
      matrixGt_2 h f μ j = matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := matrixGtIdentity_6 (μ := μ) hi hj0 (show j < rangeInProof_59 f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : matrixGt_2 h f μ j = matrixGt_2 h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (rangeInProof_59 f (i + 1) - j) j (by omega) hj]
  unfold matrixGtRange_2; rw [Nat.cast_sub hj']; ring

private theorem matrixGtBound_3 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : rangeInProof_59 f (i + 1) ≤ j) :
    matrixGt_2 h f μ j - matrixGt_2 h f μ (j + 1) ≤ μ i := by
  by_cases hAlgebraMapEqJInv : rangeInProof_59 f h ≤ j
  · rw [matrixGtEqZero hAlgebraMapEqJInv, matrixGtEqZero (show rangeInProof_59 f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at hAlgebraMapEqJInv
    obtain ⟨k, hk, h1, h2⟩ := existsAlgebraMapMinor hAlgebraMapEqJInv
    rw [matrixGtIdentity_6 hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := monotoneRange_4 (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem matrixGtBound_2 (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < rangeInProof_59 f i) :
    μ i ≤ matrixGt_2 h f μ j - matrixGt_2 h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := existsAlgebraMapMinor (lt_of_lt_of_le hj (monotoneRange_4 (f := f) hi.le))
  rw [matrixGtIdentity_6 hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := monotoneRange_4 (f := f) (show i ≤ k by omega)
  omega

theorem mulLeMatrixGt (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : matrixGtRange_2 h f μ i - (j : ℝ) * μ i ≤ matrixGt_2 h f μ j := by
  have hupImpl : ∀ d, matrixGtRange_2 h f μ i - ((rangeInProof_59 f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      matrixGt_2 h f μ (rangeInProof_59 f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (matrixGtEqMul hi (monotoneRange_4 (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := matrixGtBound_3 hμ hanti hi (show rangeInProof_59 f (i + 1) ≤ rangeInProof_59 f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have hdownImpl : ∀ d, d ≤ rangeInProof_59 f i → matrixGtRange_2 h f μ i - ((rangeInProof_59 f i - d : ℕ) : ℝ) * μ i ≤
      matrixGt_2 h f μ (rangeInProof_59 f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (matrixGtEqMul hi le_rfl (monotoneRange_4 (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := matrixGtBound_2 hanti hi (show rangeInProof_59 f i - (d + 1) < rangeInProof_59 f i by omega)
      rw [show rangeInProof_59 f i - (d + 1) + 1 = rangeInProof_59 f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ rangeInProof_59 f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (rangeInProof_59 f i) with hj | hj
  · have := hdownImpl (rangeInProof_59 f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ rangeInProof_59 f (i + 1)
    · exact (matrixGtEqMul hi hj hj2).ge
    · have := hupImpl (j - rangeInProof_59 f (i + 1))
      rwa [show rangeInProof_59 f (i + 1) + (j - rangeInProof_59 f (i + 1)) = j by omega] at this

theorem tangentLeMatrixGt (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : tangentImpl h f μ i j ≤ matrixGt_2 h f μ j := by
  unfold tangentImpl
  exact max_le (matrixGtNonneg hμ j) (mulLeMatrixGt hμ hanti hi j)

theorem tangentNonneg_2 (i j : ℕ) : 0 ≤ tangentImpl h f μ i j := by unfold tangentImpl; exact le_max_left _ _

theorem tangentEqMul (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    tangentImpl h f μ i j = matrixGtRange_2 h f μ i - (j : ℝ) * μ i := by
  unfold tangentImpl
  apply max_eq_right
  have h1 : (j : ℝ) ≤ rangeInProof_59 f (i + 1) := by exact_mod_cast (show j ≤ rangeInProof_59 f (i + 1) by rw [rangeIdentity_119]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := matrixGtNonneg (f := f) hμ (rangeInProof_59 f (i + 1))
  unfold matrixGtRange_2
  linarith

theorem antitoneTangent {i : ℕ} (hValuePos_29 : 0 ≤ μ i) : Antitone (tangentImpl h f μ i) := by
  intro a b hab
  unfold tangentImpl
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 hValuePos_29
  linarith

theorem tangentNonneg {i : ℕ} (hValuePos_29 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ tangentImpl h f μ i j - tangentImpl h f μ i (j + 1) ∧
      tangentImpl h f μ i j - tangentImpl h f μ i (j + 1) ≤ μ i := by
  have e : tangentImpl h f μ i (j + 1) = max 0 ((matrixGtRange_2 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangentImpl; congr 1; push_cast; ring
  rw [e]
  unfold tangentImpl
  exact ArtinLSeries.LocalImpl.FloorAddFractCastChooseTwoTheory.maxNonneg_2 hValuePos_29

theorem tangentIdentity_4 {i : ℕ} (hValuePos_29 : 0 ≤ μ i) (j : ℕ) :
    tangentImpl h f μ i j - tangentImpl h f μ i (j + 1) = μ i ∨ tangentImpl h f μ i (j + 1) = 0 := by
  have e : tangentImpl h f μ i (j + 1) = max 0 ((matrixGtRange_2 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangentImpl; congr 1; push_cast; ring
  rw [e]
  unfold tangentImpl
  exact ArtinLSeries.LocalImpl.FloorAddFractCastChooseTwoTheory.maxIdentity_35 hValuePos_29

theorem rangeEqMul_15 (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), tangentImpl h f μ i j =
      (f i : ℝ) * matrixGtRange_2 h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), tangentImpl h f μ i j = matrixGtRange_2 h f μ i - (j : ℝ) * μ i :=
    fun j hj => tangentEqMul hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ArtinLSeries.LocalImpl.FloorAddFractCastChooseTwoTheory.rangeEqMul_2]
  ring

theorem icoEqMatrixGt {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (rangeInProof_59 f i) (rangeInProof_59 f (i + 1)), matrixGt_2 h f μ j =
      (f i : ℝ) * matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := rangeIdentity_119 (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show rangeInProof_59 f (i + 1) - rangeInProof_59 f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), matrixGt_2 h f μ (rangeInProof_59 f i + k) =
      matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [matrixGtEqMul (j := rangeInProof_59 f i + k) hi (by omega) (by omega)]
    unfold matrixGtRange_2
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, ArtinLSeries.LocalImpl.FloorAddFractCastChooseTwoTheory.rangeEqMul_2,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem rangeIdentity_74 :
    ∑ j ∈ Finset.range (rangeInProof_59 f h), matrixGt_2 h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (rangeInProof_59 f n), matrixGt_2 h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * matrixGt_2 h f μ (rangeInProof_59 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [rangeInProof_59]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (monotoneRange_4 (f := f) (Nat.le_succ n)), ih (by omega),
        icoEqMatrixGt (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem rangeIdentity_156 (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), tangentImpl h f μ i j -
        ∑ j ∈ Finset.range (rangeInProof_59 f h), matrixGt_2 h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (rangeInProof_59 f i : ℝ) := by
  rw [rangeIdentity_74, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rangeEqMul_15 hμ (Finset.mem_range.1 hi)]
  unfold matrixGtRange_2
  rw [rangeIdentity_119, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (matrixGtRange_2 h f μ i / μ i) * μ i < t then Int.fract (matrixGtRange_2 h f μ i / μ i) * μ i else 0

def maxDrop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem dropNonneg {t : ℝ} {i : ℕ} (hValuePos_29 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) hValuePos_29
  · exact le_rfl

private theorem dropLtT {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem maxDropLeTangent {t : ℝ} {i : ℕ} (hValuePos_29 : 0 ≤ μ i) (j : ℕ) :
    maxDrop h f μ t i j ≤ tangentImpl h f μ i j := by
  unfold maxDrop tangentImpl
  have := dropNonneg (h := h) (f := f) (t := t) hValuePos_29
  exact max_le_max le_rfl (by linarith)

theorem tangentLtMaxDrop {t : ℝ} (ht : 0 < t) {i : ℕ} (hValuePos_29 : 0 ≤ μ i) (j : ℕ) :
    tangentImpl h f μ i j - t < maxDrop h f μ t i j := by
  unfold maxDrop tangentImpl
  have hd := dropLtT (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem maxDropIdentity (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    maxDrop h f μ t i j - maxDrop h f μ t i (j + 1) = 0 ∨
      (t ≤ maxDrop h f μ t i j - maxDrop h f μ t i (j + 1) ∧
        maxDrop h f μ t i j - maxDrop h f μ t i (j + 1) ≤ μ i) := by
  have hl1Impl : maxDrop h f μ t i (j + 1) =
      max 0 (matrixGtRange_2 h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold maxDrop; congr 1; push_cast; ring
  rw [hl1Impl]
  exact ArtinLSeries.LocalImpl.FloorAddFractCastChooseTwoTheory.maxIdentity_42 ht htμ j _ rfl

theorem rangeBound_50 {t : ℝ} (ht : 0 < t) {i : ℕ} (hValuePos_29 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), tangentImpl h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), maxDrop h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (tangentLtMaxDrop (h := h) (f := f) (μ := μ) ht hValuePos_29 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end ArtinLSeries.LocalImpl.StarCondition

