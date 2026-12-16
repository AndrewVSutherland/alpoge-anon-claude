import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

namespace Arithmetic.Hyperbolic.StarSumNormStarTheory

open Arithmetic.Hyperbolic

variable {N : ℕ}

theorem valueNonneg_9 (v : Space N) : 0 ≤ detIdentity v := by
  unfold detIdentity; positivity

theorem normIdentity_3 (c : ℂ) (y : Space N) : detIdentity (c • y) = ‖c‖ ^ 2 * detIdentity y := by
  unfold detIdentity; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem detIdentityBound (a b : Space N) : detIdentity (a - b) ≤ 2 * detIdentity a + 2 * detIdentity b := by
  unfold detIdentity; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem starLeDetIdentity (a b : Space N) : ‖star a ⬝ᵥ b‖ ≤ detIdentity a + detIdentity b := by
  unfold detIdentity dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem detIdentityLeCard_3 {M : ℝ} {v : Space N} (h : ‖v‖ ≤ M) : detIdentity v ≤ N * M ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem detIdentityIdentity_4 (a b : Space N) (c : ℂ) :
    detIdentity (a - c • b) = detIdentity a + ‖c‖ ^ 2 * detIdentity b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold detIdentity dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem normLeDetIdentity_2 (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := by gcongr
    _ = detIdentity v := Real.sq_sqrt h0

theorem continuousDetIdentity : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem detIdentityNeZero {v : Space N} (hvImpl : v ≠ 0) : detIdentity v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hvImpl
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ detIdentity v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end Arithmetic.Hyperbolic.StarSumNormStarTheory
