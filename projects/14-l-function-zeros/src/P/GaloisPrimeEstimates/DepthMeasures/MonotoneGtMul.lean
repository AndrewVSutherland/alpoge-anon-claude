module
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.RegularizedInv
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

theorem mulEqMax_2 (y : ℝ) : y * regularizedInv y = 1 - (max (1 - y) 0) ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · norm_num [regularizedInv]
  · rw [regularizedInv, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hy

theorem valueNonneg_103 {y : ℝ} (hy : 0 < y) : 0 ≤ regularizedInv y := by
  have h1 : max (1 - y) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h4 : (max (1 - y) 0) ^ 4 ≤ 1 := pow_le_one₀ (le_max_right _ _) h1
  exact div_nonneg (by linarith) hy.le

theorem divLeIffLeOrGtLe {y : ℝ} (hy : 0 < y) : regularizedInv y ≤ 4 := by
  rw [regularizedInv, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    norm_num
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg (y - 2))]

theorem monotoneGtMul_2 : Monotone fun y : ℝ => y * regularizedInv y := by
  intro a b hab
  simp only [mulEqMax_2]
  have h : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max (by linarith) le_rfl
  have h4 : (max (1 - b) 0) ^ 4 ≤ (max (1 - a) 0) ^ 4 := pow_le_pow_left₀ (le_max_right _ _) h 4
  linarith

end ZeroFreeHalfPlane.DepTauCardDepData
