module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.LogMax

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem logMaxNonneg (S : Finset ℕ) (v : ℝ) : 0 ≤ logMax_5 S v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _)

theorem continuousLogMax (S : Finset ℕ) : Continuous (logMax_5 S) := by
  unfold logMax_5
  exact continuous_finsetSum _ fun p _ => by fun_prop

theorem logMaxLeIocPrime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    logMax_5 S v ≤ iocPrime (rexp v) := by
  have hN : rexp v < (max (S.sup id) ⌈rexp v⌉₊ : ℕ) + 1 := by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith
  rw [iocPrimeEqPrimes hN]
  unfold logMax_5
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _))
  simp only [primesInProof_6, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem logBound_583 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ Real.log 4 * rexp v) :
    (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' * rexp (-v) := by
  have hx0 : 0 < x := by linarith
  have hMulNeZeroDistinct : 0 < x' := by linarith
  have hlength : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  obtain ⟨_, k1Impl⟩ := rexpNonneg hlength v
  have logHeightLeFinrank : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
  calc (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v
      ≤ (12 * rexp (Real.log x' - v) * rexp (-v)) * (Real.log 4 * rexp v) :=
        mul_le_mul k1Impl hg hg0 (by positivity)
    _ = 12 * Real.log 4 * x' * rexp (-v) := by
      rw [Real.exp_sub, Real.exp_log hMulNeZeroDistinct, div_eq_mul_inv, ← Real.exp_neg]
      linear_combination (12 * Real.log 4 * x' * rexp (-v)) * logHeightLeFinrank

theorem integrableOnGtLog {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (hgcImpl : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    IntegrableOn (fun v => (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v)
      (Ioi (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hlength : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h1 := continuousMaxRexp (Real.log x)
  have h2 := continuousMaxRexp (Real.log x')
  have hcont : Continuous fun v =>
      (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v := by
    unfold maxRexpRexp
    fun_prop
  have hE : IntegrableOn (fun v => 12 * Real.log 4 * x' * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  obtain ⟨mvPolynomialInProof, _⟩ := rexpNonneg hlength v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg mvPolynomialInProof (hg0 v))]
  exact logBound_583 hx hxx (hg0 v) (hg v)

theorem ioiLeLog {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (hZImpl : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v)
    (hValueEqZero_21 : ∀ v, v ≤ Real.log Z → g v = 0) :
    ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' / Z := by
  have hx0 : 0 < x := by linarith
  have hlength : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hc : 0 ≤ 12 * Real.log 4 * x' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have : 0 < x' := by linarith
    positivity
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ → ℝ,
      B = Set.indicator (Ioi (Real.log Z)) fun v => 12 * Real.log 4 * x' * rexp (-v) := ⟨_, rfl⟩
  have hBi : Integrable B := by
    rw [hBdefImpl]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (Real.log Z) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  have hB : ∫ v, B v = 12 * Real.log 4 * x' / Z := by
    rw [hBdefImpl, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have hptImpl : ∀ v, (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v ≤ B v := by
    intro v
    by_cases hvImpl : Real.log Z < v
    · rw [hBdefImpl, Set.indicator_of_mem (Set.mem_Ioi.2 hvImpl)]
      exact logBound_583 hx hxx (hg0 v) (hg v)
    · rw [hValueEqZero_21 v (not_lt.1 hvImpl), mul_zero, hBdefImpl, Set.indicator_of_notMem (fun h => hvImpl (Set.mem_Ioi.1 h))]
  have hB0 : ∀ v, 0 ≤ B v := fun v => by
    rw [hBdefImpl]
    exact Set.indicator_nonneg (fun v _ => mul_nonneg hc (Real.exp_pos _).le) v
  calc ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (rexpNonneg hlength v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall hptImpl)
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * Real.log 4 * x' / Z := hB

end ZeroFreeHalfPlane
