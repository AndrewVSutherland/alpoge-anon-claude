import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.LSeriesEqHeightOneSpectrum

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma heightOneSpectrumMemAsIdeal (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v hvImpl
  exact Ideal.dvd_span_singleton.mpr hvImpl

private lemma idealStrictBound (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma idealLtOne_2 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := idealStrictBound v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma idealNeZero_9 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := idealLtOne_2 v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma prodIdentity_160 (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    heightOneSpectrumAsIdeal_2 N K s = ∏ v ∈ (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold heightOneSpectrumAsIdeal_2
  rw [finprod_eq_prod_of_mulSupport_subset (s := (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v hvImpl
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using hvImpl
    simp only [hv', ↓reduceIte]
  · intro v hvImpl
    simp only [Function.mem_mulSupport] at hvImpl
    have hvImpl : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at hvImpl
    rw [Set.Finite.coe_toFinset]
    exact hvImpl

open scoped Classical in
private lemma heightOneSpectrumEqSum (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v hvImpl
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using hvImpl
    simp only [hv', ↓reduceIte]
  · intro v hvImpl
    simp only [Function.mem_support] at hvImpl
    have hvImpl : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at hvImpl
    rw [Set.Finite.coe_toFinset]
    exact hvImpl

theorem expIdentity_135 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    heightOneSpectrumAsIdeal_2 N K s =
      exp (-LSeries (fun n ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [lSeriesEqHeightOneSpectrum hN hs, heightOneSpectrumEqSum N hN s, prodIdentity_160 N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (idealNeZero_9 v hs)]

theorem differentiableInProof_11 {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (heightOneSpectrumAsIdeal_2 N K) := by
  have h : heightOneSpectrumAsIdeal_2 N K = ∏ v ∈ (heightOneSpectrumMemAsIdeal (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, prodIdentity_160 N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have hNeInProof : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := idealStrictBound v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl hNeInProof))

theorem valueNeZero_225 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : heightOneSpectrumAsIdeal_2 N K s ≠ 0 := by
  rw [expIdentity_135 hN hs]
  exact Complex.exp_ne_zero _

end SchemeSettingImpl

end DeductionImpl
