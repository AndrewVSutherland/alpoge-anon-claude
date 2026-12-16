module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IocPrimeExp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

def primesInProof_6 (N : ℕ) : Finset ℕ := (Finset.Ioc 0 N).filter Nat.Prime

theorem iocEqPrimes {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ primesInProof_6 N, if log p ≤ u then w p else 0 := by
  rw [primesInProof_6, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have key : ∀ p : ℕ, 0 < p → (p ≤ ⌊exp u⌋₊ ↔ log p ≤ u) := fun p hp => by
    rw [Nat.le_floor_iff (exp_pos u).le, log_le_iff_le_exp (by exact_mod_cast hp)]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hle⟩, hp⟩
    have hlt : (p : ℝ) < N + 1 := lt_of_le_of_lt ((Nat.le_floor_iff (exp_pos u).le).1 hle) hN
    exact ⟨⟨h0, Nat.lt_succ_iff.mp (by exact_mod_cast hlt)⟩, hp, (key p h0).1 hle⟩
  · rintro ⟨⟨h0, _⟩, hp, differentiableOnEqExp⟩
    exact ⟨⟨h0, (key p h0).2 differentiableOnEqExp⟩, hp⟩

theorem iocPrimeEqPrimes {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    iocPrime (exp u) = ∑ p ∈ primesInProof_6 N, log p * max (u - log p) 0 := by
  rw [iocPrime, iocEqPrimes hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primesInProof_6, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem chebyshevEqPrimes {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    Chebyshev.theta (exp u) = ∑ p ∈ primesInProof_6 N, if log p ≤ u then log p else 0 :=
  iocEqPrimes hN fun p => log p

theorem hasDerivAtGtMax {a u : ℝ} (h : a ≠ u) :
    HasDerivAt (fun v => max (v - a) 0) (if a < u then 1 else 0) u := by
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, ↓reduceIte]
    have logHeightLeFinrank : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun v => v - a := by
      filter_upwards [eventually_gt_nhds h] with v hvImpl
      exact max_eq_left (by linarith)
    exact ((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq logHeightLeFinrank
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    have logHeightLeFinrank : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h] with v hvImpl
      exact max_eq_right (by linarith)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq logHeightLeFinrank

theorem primesEqIocPrime (u : ℝ) : ∃ N : ℕ,
    (fun v => ∑ p ∈ primesInProof_6 N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => iocPrime (exp v) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  refine ⟨N, ?_⟩
  filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hvImpl
  exact (iocPrimeEqPrimes (by linarith)).symm

theorem continuousGtIocPrime : Continuous fun u : ℝ => iocPrime (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, logHeightLeFinrank⟩ := primesEqIocPrime u
  refine ContinuousAt.congr ?_ logHeightLeFinrank
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem hasDerivAtGtIocPrime {u : ℝ} (hu : u ∉ Set.range fun n : ℕ => log (n : ℝ)) :
    HasDerivAt (fun v => iocPrime (exp v)) (Chebyshev.theta (exp u)) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have logHeightLeFinrank : (fun v => ∑ p ∈ primesInProof_6 N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => iocPrime (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hvImpl
    exact (iocPrimeEqPrimes (by linarith)).symm
  have hθ : Chebyshev.theta (exp u) =
      ∑ p ∈ primesInProof_6 N, log p * (if log p < u then 1 else 0) := by
    rw [chebyshevEqPrimes (by linarith)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hNeInProof : log (p : ℝ) ≠ u := fun h => hu ⟨p, h⟩
    by_cases h : log (p : ℝ) < u
    · simp only [h.le, h, ↓reduceIte, mul_one]
    · have h' : ¬ log (p : ℝ) ≤ u := fun h' => h (lt_of_le_of_ne h' hNeInProof)
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [hθ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ logHeightLeFinrank.symm
  exact HasDerivAt.fun_sum fun p _ => (hasDerivAtGtMax fun h => hu ⟨p, h⟩).const_mul (log p)

theorem iocPrimeEqZero {u : ℝ} (hu : u ≤ 0) : iocPrime (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := by
    have := exp_le_one_iff.mpr hu
    norm_num
    linarith
  rw [iocPrimeEqPrimes h1]
  have h2 : primesInProof_6 1 = ∅ := by decide
  rw [h2, Finset.sum_empty]

theorem iocPrimeNonneg_2 (u : ℝ) : 0 ≤ iocPrime (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [iocPrimeEqPrimes (by linarith)]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)

theorem iocPrimeLeLog (u : ℝ) : iocPrime (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  rcases le_or_gt u 0 with hu | hu
  · rw [iocPrimeEqZero hu]
    positivity
  have hint : IntervalIntegrable (fun v => Chebyshev.theta (exp v)) volume 0 u :=
    (Chebyshev.theta_mono.comp exp_monotone).intervalIntegrable
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le (fun v => iocPrime (exp v))
    (fun v => Chebyshev.theta (exp v)) hu.le (Set.countable_range _)
    continuousGtIocPrime.continuousOn (fun x hx => hasDerivAtGtIocPrime hx.2) hint
  have hle : ∫ v in (0 : ℝ)..u, Chebyshev.theta (exp v) ≤ ∫ v in (0 : ℝ)..u, log 4 * exp v :=
    intervalIntegral.integral_mono_on hu.le hint
      ((by fun_prop : Continuous fun v => log 4 * exp v).intervalIntegrable 0 u)
      fun v _ => Chebyshev.theta_le_log4_mul_x (exp_pos v).le
  rw [hftc, iocPrimeEqZero le_rfl, intervalIntegral.integral_const_mul, integral_exp,
    exp_zero, sub_zero] at hle
  have : log 4 * (exp u - 1) ≤ log 4 * exp u := mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

theorem iocPrimeLeOne (u : ℝ) : |iocPrime (exp u) * exp (-u) - 1| ≤ 1 := by
  have h1 := iocPrimeNonneg_2 u
  have h2 := iocPrimeLeLog u
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ iocPrime (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : iocPrime (exp u) * exp (-u) ≤ log 4 := by
    calc iocPrime (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem continuousGtIocPrime_3 :
    Continuous fun u : ℝ => iocPrime (exp u) * exp (-u) - 1 :=
  (continuousGtIocPrime.mul (continuous_exp.comp continuous_neg)).sub continuous_const

end ZeroFreeHalfPlane
