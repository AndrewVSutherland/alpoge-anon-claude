import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.HasSumEqLog

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma heightOneSpectrumMemAsIdeal (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v hvImpl => Ideal.dvd_span_singleton.mpr hvImpl

private lemma idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma coeffIdentity_5 (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := heightOneSpectrumMemAsIdeal (K := K) N hN
  unfold heightOneSpectrumIcc_3
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    have hNMembership : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp hvImpl
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1Impl : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨hNMembership, h⟩, ite_eq_left h]
      subst h
      have h2 := idealBound_3 v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have differentiableOnEqExp : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have hLogDistinct : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr differentiableOnEqExp
      have hk0Impl : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v hvImpl
    rw [Set.Finite.coe_toFinset]
    by_contra integralClosureAdjoin
    exact hvImpl (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => integralClosureAdjoin h'.1)

private lemma logEqSum (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact coeffIdentity_5 N hN n

theorem lSeriesSummableLog {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [logEqSum N hN]
  exact LSeriesSummable.sum fun v _ => (hasSumEqLog (idealBound_3 v) hs).summable

open scoped Classical in
theorem lSeriesEqHeightOneSpectrum {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := heightOneSpectrumMemAsIdeal (K := K) N hN
  rw [logEqSum N hN,
    LSeries_sum fun v _ => (hasSumEqLog (idealBound_3 v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v hvImpl => ?_
    have hNMembership : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp hvImpl
    rw [ite_eq_left hNMembership]
    exact (hasSumEqLog (idealBound_3 v) hs).tsum_eq
  · intro v hvImpl
    rw [Set.Finite.coe_toFinset]
    by_contra integralClosureAdjoin
    exact hvImpl (ite_eq_right integralClosureAdjoin)

end SchemeSettingImpl

end DeductionImpl
