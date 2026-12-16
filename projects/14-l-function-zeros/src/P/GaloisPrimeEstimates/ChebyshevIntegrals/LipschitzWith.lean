module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.Primes
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiIdentity4

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

theorem iocPrimeEqPrimes_2 (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    iocPrime_2 a (exp u) = ∑ p ∈ primesInProof_6 N, a p * log p * max (u - log p) 0 := by
  rw [iocPrime_2, iocEqPrimes hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primesInProof_6, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem continuousGtIocPrime_4 (a : ℕ → ℝ) :
    Continuous fun u : ℝ => iocPrime_2 a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have logHeightLeFinrank : (fun v => ∑ p ∈ primesInProof_6 N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => iocPrime_2 a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hvImpl
    exact (iocPrimeEqPrimes_2 a (by linarith)).symm
  refine ContinuousAt.congr ?_ logHeightLeFinrank
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem iocPrimeNonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ iocPrime_2 a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [iocPrimeEqPrimes_2 a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem iocPrimeBound {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    iocPrime_2 a (exp u) ≤ iocPrime (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [iocPrimeEqPrimes_2 a (by linarith), iocPrimeEqPrimes (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem iocPrimeExp_2 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |iocPrime_2 a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := iocPrimeNonneg ha u
  have h2 := (iocPrimeBound ha' u).trans (iocPrimeLeLog u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ iocPrime_2 a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : iocPrime_2 a (exp u) * exp (-u) ≤ log 4 := by
    calc iocPrime_2 a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem iocPrimeExp_3 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |iocPrime_2 a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := iocPrimeExp_2 ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |iocPrime_2 a (exp u) * exp (-u) - α|
      ≤ |iocPrime_2 a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem continuousGtIocPrime_2 (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => iocPrime_2 a (exp u) * exp (-u) - α :=
  ((continuousGtIocPrime_4 a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem hasDerivAtIocPrime (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (iocPrimeRexp a α)
      (iocPrime_2 a (exp t) * exp (-t) - α) t :=
  ((continuousGtIocPrime_2 a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuousInProof_46 (a : ℕ → ℝ) (α : ℝ) :
    Continuous (iocPrimeRexp a α) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAtIocPrime a α t).continuousAt

theorem addBound_284 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |iocPrimeRexp a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => iocPrime_2 a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact iocPrimeExp_3 ha ha' α u
  simpa [iocPrimeRexp, Real.norm_eq_abs] using h

theorem lipschitzWithInProof_8 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (iocPrimeRexp a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := continuousGtIocPrime_2 a α
  rw [Real.dist_eq, Real.dist_eq, iocPrimeRexp, iocPrimeRexp,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => iocPrime_2 a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact iocPrimeExp_2 ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end ZeroFreeHalfPlane
