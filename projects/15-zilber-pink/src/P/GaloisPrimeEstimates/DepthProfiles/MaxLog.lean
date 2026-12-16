module
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.RegularizedInv

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Set

private theorem powIdentity_258 {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    regularizedInv y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [regularizedInv, h, div_eq_iff hy.ne']
  ring

private theorem unfoldMaxEqRightEq {y : ℝ} (hy : 1 ≤ y) : regularizedInv y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [regularizedInv, h]
  norm_num

theorem oneLePow_40 {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem valueNonneg_103 {y : ℝ} (hy : 0 < y) : 0 ≤ regularizedInv y := by
  rcases le_total y 1 with h | h
  · rw [powIdentity_258 hy h]
    linarith [oneLePow_40 h]
  · rw [unfoldMaxEqRightEq h]
    positivity

theorem divLeIffLeOrGtLe {y : ℝ} (hy : 0 < y) : regularizedInv y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [powIdentity_258 hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [unfoldMaxEqRightEq h, div_le_iff₀ (by linarith)]
    linarith

theorem mulLeMax_11 {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ regularizedInv y := by
  rcases le_total y 1 with h | h
  · rw [powIdentity_258 hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [unfoldMaxEqRightEq h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem maxNonneg_10 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ regularizedInv y := by
  rcases hy.lt_or_eq with h | h
  · exact valueNonneg_103 h
  · subst h
    simp [regularizedInv]

theorem maxBound_85 {y : ℝ} (hy : 0 ≤ y) : regularizedInv y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact divLeIffLeOrGtLe h
  · subst h
    simp [regularizedInv]

theorem measurableMax_2 : Measurable regularizedInv := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem intervalIntegrableMax {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable regularizedInv volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' measurableMax_2.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖regularizedInv x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (maxNonneg_10 hx0)]
  exact maxBound_85 hx0

private theorem powIdentity_105 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    regularizedLog y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, regularizedInv u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact powIdentity_258 hu.1 (hu.2.trans hy1)
  rw [regularizedLog, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem logIdentity_29 {y : ℝ} (hy : 1 ≤ y) :
    regularizedLog y = 25 / 12 + log y := by
  have h01Impl := intervalIntegrableMax (le_refl (0 : ℝ)) zero_le_one
  have submoduleSubfield_55 := intervalIntegrableMax zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [regularizedLog, ← intervalIntegral.integral_add_adjacent_intervals h01Impl submoduleSubfield_55]
  have e1 : ∫ u in (0 : ℝ)..1, regularizedInv u = 25 / 12 := by
    have h := powIdentity_105 (y := 1) zero_le_one le_rfl
    rw [regularizedLog] at h
    rw [h]
    norm_num
  have hEqImpl : Set.EqOn regularizedInv (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact unfoldMaxEqRightEq hu.1
  rw [e1, intervalIntegral.integral_congr hEqImpl, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem maxNonneg_3 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ regularizedLog y :=
  intervalIntegral.integral_nonneg hy fun u hu => maxNonneg_10 hu.1

theorem maxLeMul_7 {y : ℝ} (hy : 0 ≤ y) : regularizedLog y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (intervalIntegrableMax le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => maxBound_85 hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [regularizedLog]
  linarith

theorem maxBound_12 {y : ℝ} (hy : 0 < y) : regularizedLog y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [powIdentity_105 hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [logIdentity_29 h]
    linarith [le_max_left (log y) 0]

theorem hasDerivAtMax {y : ℝ} (hy : 0 < y) :
    HasDerivAt regularizedLog (regularizedInv y) y := by
  have hc : ContinuousAt regularizedInv y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrableMax le_rfl hy.le)
    measurableMax_2.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem maxLog {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |regularizedLog y₁ / y₁ - regularizedLog y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => regularizedLog (exp s) * exp (-s))
      (regularizedInv (exp t) - regularizedLog (exp t) * exp (-t)) t := by
    intro t
    have h1 := (hasDerivAtMax (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : regularizedInv (exp t) * exp t * exp (-t) + regularizedLog (exp t) * (exp (-t) * -1) =
        regularizedInv (exp t) - regularizedLog (exp t) * exp (-t) := by
      linear_combination regularizedInv (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖regularizedInv (exp t) - regularizedLog (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have g0Impl := valueNonneg_103 (exp_pos t)
    have subgroupInProof_2 := divLeIffLeOrGtLe (exp_pos t)
    have mvPolynomialInProof : 0 ≤ regularizedLog (exp t) * exp (-t) :=
      mul_nonneg (maxNonneg_3 (exp_pos t).le) (exp_pos _).le
    have k4 : regularizedLog (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc regularizedLog (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (maxLeMul_7 (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end ZeroFreeHalfPlane
