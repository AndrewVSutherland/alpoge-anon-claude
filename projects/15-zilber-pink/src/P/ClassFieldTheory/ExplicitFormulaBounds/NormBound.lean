import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity

namespace DeductionImpl
namespace Core
namespace IsCompactContDiffCondition

open Complex Filter Topology MeasureTheory

private lemma normEqSub_2 (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 2‖ = x - 2 := by
  rw [show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma normEqSub (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 1‖ = x - 1 := by
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma normEqPow_9 (s : ℂ) : ‖(2 : ℂ) ^ (s + 1)‖ = (2 : ℝ) ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
  simpa using h

private lemma normEqPow_13 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖(x : ℂ) ^ (s + 1)‖ = x ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x) (s + 1)
  simpa using h

private lemma normLePow_31 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖ ≤
      (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
  calc ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
      ≤ ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ :=
        norm_add_le _ _
    _ ≤ ‖(x : ℂ) - 2‖ + ‖((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
        rw [norm_mul, normEqSub_2 x hx, normEqSub x hx, normEqPow_9,
          normEqPow_13 x hx]

private lemma normBoundInProof_185 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    ‖coreInProof_7 x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
      ‖s * (s + 1)‖ := by
  rw [powIdentity_54 x hx s h₀ h₁, norm_div]
  gcongr
  exact normLePow_31 x hx s

theorem normBoundInProof_57 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖coreInProof_7 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  have h₀ : ρ ≠ 0 := by
    rintro rfl
    norm_num at hρ
  have h₁ : ρ ≠ -1 := by
    rintro rfl
    norm_num at hρ
  have e : ρ.re + 1 = 3 / 2 := by rw [hρ]; norm_num
  have h := normBoundInProof_185 x hx ρ h₀ h₁
  rw [e] at h
  refine h.trans ?_
  gcongr ?_ / _
  have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [h32]
  nlinarith [mul_le_mul_of_nonneg_left hs.le (show (0 : ℝ) ≤ x - 1 by linarith)]

private lemma powIdentity_147 (y : ℝ) : y ^ (3 : ℝ) = y ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma powBoundInProof_987 (x : ℝ) (hx : 2 ≤ x) (σ : ℝ) (hσ : σ ≤ 2) :
    (x - 2) + (x - 1) * (2 : ℝ) ^ (σ + 1) + x ^ (σ + 1) ≤ x ^ 3 + 9 * x := by
  have h2 : (2 : ℝ) ^ (σ + 1) ≤ 8 := by
    calc (2 : ℝ) ^ (σ + 1) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by rw [powIdentity_147]; norm_num
  have hxx : x ^ (σ + 1) ≤ x ^ 3 := by
    calc x ^ (σ + 1) ≤ x ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ 3 := powIdentity_147 x
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ x - 1 by linarith)]

theorem normLePow_7 (x : ℝ) (hx : 2 ≤ x) (t : ℝ) :
    ‖coreInProof_7 x (2 + t * I)‖ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by
  set s : ℂ := 2 + t * I with hs_defImpl
  have hreImpl : s.re = 2 := by simp [hs_defImpl]
  have h₀ : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hreImpl] at this
    norm_num at this
  have h₁ : s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    rw [hreImpl] at this
    norm_num at this
  have h := normBoundInProof_185 x hx s h₀ h₁
  have hnum := powBoundInProof_987 x hx s.re (by rw [hreImpl])
  have hden : 1 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hsq : ‖s * (s + 1)‖ ^ 2 = (4 + t ^ 2) * (9 + t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
      simp [hs_defImpl]
      ring
    nlinarith [norm_nonneg (s * (s + 1)), sq_nonneg t]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hx3 : (0 : ℝ) ≤ x ^ 3 + 9 * x := by
    have : (0 : ℝ) ≤ x := by linarith
    positivity
  calc ‖coreInProof_7 x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
        ‖s * (s + 1)‖ := h
    _ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by gcongr ?_ / _
    _ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by gcongr

theorem normBoundInProof_175 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (hs : s.re ≤ 2) (h₀ : s ≠ 0)
    (h₁ : s ≠ -1) : ‖coreInProof_7 x s‖ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by
  refine (normBoundInProof_185 x hx s h₀ h₁).trans ?_
  gcongr ?_ / _
  exact powBoundInProof_987 x hx s.re hs

end IsCompactContDiffCondition
end Core
end DeductionImpl
