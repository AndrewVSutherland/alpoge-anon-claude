module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.RegularizedInv
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.MaxRexp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.PrimesEqPrime

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem powIdentity_258 {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    regularizedInv y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  unfold regularizedInv
  rw [max_eq_left (by linarith)]
  field_simp
  ring

theorem unfoldMaxEqRightEq {y : ℝ} (h : 1 ≤ y) : regularizedInv y = y⁻¹ := by
  unfold regularizedInv
  rw [max_eq_right (by linarith)]
  simp

theorem hasDerivAtGtPow_7 (u : ℝ) :
    HasDerivAt (fun u : ℝ => 4 * u - 3 * u ^ 2 + 4 / 3 * u ^ 3 - u ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
  have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
    ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
  convert h using 1
  · ext x
    simp
  · norm_num
    ring

theorem powIdentity_105 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    regularizedLog y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  unfold regularizedLog
  have hc : ∫ u in (0 : ℝ)..y, regularizedInv u =
      ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le h0] at hu
    exact powIdentity_258 hu.1 (hu.2.trans h1)
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAtGtPow_7 u) (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem intervalIntegrableVolume_5 :
    IntervalIntegrable regularizedInv volume 0 1 := by
  have hp : IntervalIntegrable (fun u : ℝ => 4 - 6 * u + 4 * u ^ 2 - u ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegrable_iff] at hp ⊢
  refine hp.congr_fun (fun u hu => ?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hu
  exact (powIdentity_258 hu.1 hu.2).symm

theorem logIdentity_29 {y : ℝ} (h : 1 ≤ y) :
    regularizedLog y = 25 / 12 + Real.log y := by
  have heq : Set.EqOn regularizedInv (fun u : ℝ => u⁻¹) (Set.uIcc 1 y) := by
    intro u hu
    rw [Set.uIcc_of_le h] at hu
    exact unfoldMaxEqRightEq hu.1
  have hcont : ContinuousOn regularizedInv (Set.uIcc 1 y) := by
    refine (continuousOn_inv₀.mono fun u hu => ?_).congr heq
    rw [Set.uIcc_of_le h] at hu
    exact Set.mem_compl_singleton_iff.2 (zero_lt_one.trans_le hu.1).ne'
  have h1 := powIdentity_105 zero_le_one le_rfl
  unfold regularizedLog at h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals intervalIntegrableVolume_5
    hcont.intervalIntegrable, h1, intervalIntegral.integral_congr heq,
    integral_inv_of_pos zero_lt_one (by linarith)]
  norm_num

theorem rexpIdentity (k : ℕ) (u : ℝ) : rexp (-(k * u)) = rexp (-u) ^ k := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem maxRexpEqRexp {u : ℝ} (hu : 0 ≤ u) :
    maxRexp 0 u * rexp (-u) = 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast rexpIdentity 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast rexpIdentity 2 u
  have e3Impl : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast rexpIdentity 3 u
  have e4 : rexp (-(4 * u)) = rexp (-u) ^ 4 := by exact_mod_cast rexpIdentity 4 u
  simp only [maxRexp, zero_sub, max_eq_left h1, e1, e2, e3Impl, e4]
  ring

theorem integrableOnGtMax_2 {b σ : ℝ} (hb : 0 ≤ b) (hσ : 0 < σ) :
    IntegrableOn (fun t => max (t - b) 0 * rexp (-(σ * t))) (Ioi 0) := by
  refine (integrableOnGtExp hσ).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith) (le_of_lt ht)) (Real.exp_pos _).le

end ZeroFreeHalfPlane
