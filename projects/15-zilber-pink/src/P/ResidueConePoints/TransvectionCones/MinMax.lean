module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.Order.MinDefCoeMaxTheory

def minMax_4 (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem minMaxIdentity_3 (x y s t : ℝ≥0) : minMax_4 x y s t = minMax_4 s t x y := by
  simp only [minMax_4, min_comm, max_comm]

theorem minMaxEqMin {x y s t : ℝ≥0} (hst : s ≤ t) :
    (minMax_4 x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [minMax_4, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem minMaxEqZero {x y s t : ℝ≥0} (h : y ≤ s) : minMax_4 x y s t = 0 := by
  unfold minMax_4
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem rangeEqAdd_5 {u v : ℕ → ℝ≥0} (hu : Antitone u) (hvImpl : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, minMax_4 (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => minMaxEqMin (hvImpl (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem rangeEqAdd_7 {u v : ℕ → ℝ≥0} (hu : Antitone u) (hvImpl : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, minMax_4 (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [minMaxIdentity_3 (u _)]
  exact rangeEqAdd_5 hvImpl hu h0.symm hN j'

end ZeroFreeHalfPlane.Cone.Order.MinDefCoeMaxTheory
