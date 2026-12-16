module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.ExpLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma valueEqZero_541 : upperHalfPlane_2.re = 0 := by simp [upperHalfPlane_2, UpperHalfPlane.re]

private lemma upperHalfPlaneEq : upperHalfPlane_2.im = 3 / 2 := by simp [upperHalfPlane_2, UpperHalfPlane.im]

private lemma eNNRealEqMatrix (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma valuePos_97 (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have hdetImpl := eNNRealEqMatrix γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at hdetImpl
  simp at hdetImpl

private lemma addIdentity_909 (γ : SL(2, ℤ)) :
    ((γ • upperHalfPlane_2 : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [upperHalfPlane_2]

private lemma powIdentity_740 (γ : SL(2, ℤ)) :
    (γ • upperHalfPlane_2).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := valuePos_97 γ
  rw [UpperHalfPlane.re, addIdentity_909, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma powIdentity_1090 (γ : SL(2, ℤ)) :
    (γ • upperHalfPlane_2).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := valuePos_97 γ
  have hdetImpl := eNNRealEqMatrix γ
  rw [UpperHalfPlane.im, addIdentity_909, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * hdetImpl

theorem coshEqPow (γ : SL(2, ℤ)) :
    Real.cosh (dist upperHalfPlane_2 (γ • upperHalfPlane_2)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := valuePos_97 γ
  have hdetImpl := eNNRealEqMatrix γ
  rw [cosh_dist', powIdentity_740, powIdentity_1090, valueEqZero_541, upperHalfPlaneEq]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * hdetImpl

private lemma coshEqPow_2 (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist upperHalfPlane_2 (γ • upperHalfPlane_2)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [coshEqPow]
  push_cast
  ring

private lemma nEqZero_5 {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma matrixSpecialLinearGroupEq_2 (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have hdetImpl : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := nEqZero_5
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := nEqZero_5
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at hdetImpl
    simp at hdetImpl
  rw [hc, mul_zero, sub_zero] at hdetImpl
  have hb : γ 0 1 = 0 := by
    apply nEqZero_5
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetImpl with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetImpl with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem iffDistSelfCoshZero (γ : SL(2, ℤ)) :
    γ • upperHalfPlane_2 = upperHalfPlane_2 ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply matrixSpecialLinearGroupEq_2
    have hLamIdentity_7 := coshEqPow_2 γ
    rw [h, dist_self, Real.cosh_zero] at hLamIdentity_7
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← hLamIdentity_7]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma coshStrictBound : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem distBound_222 {γ : SL(2, ℤ)} (hγ : γ • upperHalfPlane_2 ≠ upperHalfPlane_2) :
    2 / 5 ≤ dist upperHalfPlane_2 (γ • upperHalfPlane_2) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [iffDistSelfCoshZero]
  apply matrixSpecialLinearGroupEq_2
  have hCoshEqBy : Real.cosh (dist upperHalfPlane_2 (γ • upperHalfPlane_2)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have hLamIdentity_7 := coshEqPow_2 γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← hLamIdentity_7]; linarith [coshStrictBound]
  exact_mod_cast this

theorem distLeLog_12 {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist upperHalfPlane_2 (γ • upperHalfPlane_2) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist upperHalfPlane_2 (γ • upperHalfPlane_2)
  have hCoshEqBy : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [coshEqPow]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have hexpImpl : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have hT0Impl : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hT0Impl]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
