module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiEqLog

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem ioiLePrimes {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * iocPrime (rexp v) ≤
      ∑ p ∈ primesInProof_6 N, Real.log p *
          (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ primesInProof_6 N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := continuousGtIocPrime
  have hQ := continuousLogMax (primesInProof_6 N)
  have hleInProof : ∀ v, logMax_5 (primesInProof_6 N) v ≤ Real.log 4 * rexp v := fun v =>
    (logMaxLeIocPrime hprime v).trans (iocPrimeLeLog v)
  have i1Impl := integrableOnGtLog hx hxx hQ (logMaxNonneg _) hleInProof
  have hg0 : ∀ v, 0 ≤ iocPrime (rexp v) - logMax_5 (primesInProof_6 N) v := fun v =>
    sub_nonneg.2 (logMaxLeIocPrime hprime v)
  have hgleImpl : ∀ v, iocPrime (rexp v) - logMax_5 (primesInProof_6 N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [iocPrimeLeLog v, logMaxNonneg (primesInProof_6 N) v]
  have i2Impl := integrableOnGtLog hx hxx
    (g := fun v => iocPrime (rexp v) - logMax_5 (primesInProof_6 N) v) (hP.sub hQ) hg0 hgleImpl
  have hValueEqZero_21 : ∀ v, v ≤ Real.log N → iocPrime (rexp v) - logMax_5 (primesInProof_6 N) v = 0 := by
    intro v hvImpl
    have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
    have logHeightLeFinrank : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 hvImpl).trans_eq (Real.exp_log inlInr)
      linarith
    rw [iocPrimeEqPrimes logHeightLeFinrank, logMax_5, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * iocPrime (rexp v) =
      (∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) *
        logMax_5 (primesInProof_6 N) v) +
      ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) *
        (iocPrime (rexp v) - logMax_5 (primesInProof_6 N) v) := by
    rw [← integral_add i1Impl i2Impl]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, logEqIoi (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := ioiLeLog hx hxx (by exact_mod_cast hN) hg0 hgleImpl hValueEqZero_21
  linarith

theorem logFilterUpwards {δ : ℝ} (hδ : δ ≤ 1) (h : AtTopIicCondition_2 δ) : DepBoxCondition δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, hZImpl, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have hMulNeZeroDistinct : 0 < x' := by linarith
  have hZ1 : 1 ≤ Z := by nlinarith
  have hZ0 : 0 < Z := by linarith
  have hLogEqBy_4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (subNonneg hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, realInProof_45⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 realInProof_45, hS p hpS⟩
  have hPowEqPolynomial : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [logEqIoi (fun p hp => (hPowEqPolynomial p hp).pos) hx1 hxx]
    refine ioiLeLog hx1 hxx hZ1 (logMaxNonneg _)
      (fun v => (logMaxLeIocPrime hPowEqPolynomial v).trans (iocPrimeLeLog v)) (fun v hvImpl => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have realInProof_45 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have differentiableOnEqExp : Real.log Z < Real.log p := Real.log_lt_log hZ0 realInProof_45
    rw [max_eq_right (by linarith), mul_zero]
  have hcomapImpl : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ hZ0 (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem atTopGeLog {δ : ℝ} (hLe_112 : δ ≤ 1) (h : DepBoxCondition δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      ioiRexp t' - ioiRexp t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht ht0Impl
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp ht0Impl
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have hMulNeZeroDistinct : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have hidImpl := ioiEqLog_2 hx1 hxx
    rw [Real.log_exp] at hidImpl
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (ioiRexp (Real.log x') - ioiRexp t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := ioiLePrimes hx1 hxx hN
      rw [Real.log_exp, hidImpl] at h1
      have h2 := hS (primesInProof_6 N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have hLogEqBy : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div hMulNeZeroDistinct.ne' hx0.ne', Real.log_exp]
    have hpowImpl : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [hLogEqBy, hpowImpl] at hle
    linarith

end ZeroFreeHalfPlane
