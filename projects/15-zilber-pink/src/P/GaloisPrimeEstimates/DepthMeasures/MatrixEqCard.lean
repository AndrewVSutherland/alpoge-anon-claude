module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

def matrixEqCard (A α : ℕ) (x : ℝ) : ℝ := min 1 (max (A * x - α) 0)

private theorem rangeEqN_2 (n : ℕ) (y : ℝ) (hy : (n : ℝ) ≤ y) :
    ∑ α ∈ Finset.range n, min 1 (max (y - α) 0) = n := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro α hα
    have h1 : α + 1 ≤ n := Finset.mem_range.mp hα
    have h2 : (α : ℝ) + 1 ≤ n := by exact_mod_cast h1
    simp only [min_def, max_def]
    split_ifs <;> linarith

private theorem rangeEqY_2 (n : ℕ) : ∀ y : ℝ, 0 ≤ y → y ≤ n →
    ∑ α ∈ Finset.range n, min 1 (max (y - α) 0) = y := by
  induction n with
  | zero =>
    intro y h0 h1
    simp only [Nat.cast_zero] at h1
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ n ih =>
    intro y h0 h1
    rw [Finset.sum_range_succ]
    rcases le_or_gt y n with h | h
    · rw [ih y h0 h]
      have hd : min 1 (max (y - (n : ℝ)) 0) = 0 := by
        simp only [min_def, max_def]
        split_ifs <;> linarith
      rw [hd, add_zero]
    · rw [rangeEqN_2 n y h.le]
      push_cast at h1
      simp only [min_def, max_def]
      split_ifs <;> linarith

theorem rangeEqMul_3 (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, matrixEqCard A α x = A * x := by
  unfold matrixEqCard
  exact rangeEqY_2 A (A * x) (mul_nonneg (Nat.cast_nonneg A) hx.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg A) hx.2)

theorem addEqOne_8 {A α : ℕ} (hα : α < A) (x : ℝ) :
    matrixEqCard A α x + matrixEqCard A (A - 1 - α) (1 - x) = 1 := by
  unfold matrixEqCard
  have hle : α + 1 ≤ A := hα
  have hc : ((A - 1 - α : ℕ) : ℝ) = A - 1 - α := by
    rw [show A - 1 - α = A - (α + 1) by omega, Nat.cast_sub hle]
    push_cast
    ring
  rw [hc]
  have key : (A : ℝ) * (1 - x) - (A - 1 - α) = 1 - (A * x - α) := by ring
  rw [key]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem addBound_127 (A α : ℕ) (x : ℝ) :
    (if (α : ℝ) + 1 ≤ A * x then (1 : ℝ) else 0) ≤ matrixEqCard A α x := by
  unfold matrixEqCard
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem rangeEqZero_27 (n : ℕ) (y : ℝ) (hy : (n : ℝ) ≤ y) :
    ∑ α ∈ Finset.range n, (min 1 (max (y - α) 0) - if (α : ℝ) + 1 ≤ y then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro α hα
  have h1 : α + 1 ≤ n := Finset.mem_range.mp hα
  have h2 : (α : ℝ) + 1 ≤ n := by exact_mod_cast h1
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem rangeLeOne_3 (n : ℕ) (y : ℝ) :
    ∑ α ∈ Finset.range n, (min 1 (max (y - α) 0) - if (α : ℝ) + 1 ≤ y then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt y n with h | h
    · have hd : (min 1 (max (y - (n : ℝ)) 0) - if (n : ℝ) + 1 ≤ y then (1 : ℝ) else 0) = 0 := by
        simp only [min_def, max_def]
        split_ifs <;> linarith
      rw [hd, add_zero]
      exact ih
    · rw [rangeEqZero_27 n y h.le, zero_add]
      simp only [min_def, max_def]
      split_ifs <;> linarith

theorem rangeBound_25 (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, (matrixEqCard A α x - if (α : ℝ) + 1 ≤ A * x then 1 else 0) ≤
      if 0 < x ∧ x < 1 then 1 else 0 := by
  unfold matrixEqCard
  by_cases h : 0 < x ∧ x < 1
  · rw [if_pos h]
    exact rangeLeOne_3 A (A * x)
  · rw [if_neg h]
    have hMulNeZeroIffIdentity : x = 0 ∨ x = 1 := by
      rcases hx with ⟨h0, h1⟩
      by_contra hNeInProof
      push_neg at hNeInProof
      exact h ⟨lt_of_le_of_ne h0 (Ne.symm hNeInProof.1), lt_of_le_of_ne h1 hNeInProof.2⟩
    rcases hMulNeZeroIffIdentity with rfl | rfl
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro α _
      have hα : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      simp only [mul_zero, min_def, max_def]
      split_ifs <;> linarith
    · simp only [mul_one]
      exact (rangeEqZero_27 A A le_rfl).le

end ZeroFreeHalfPlane
