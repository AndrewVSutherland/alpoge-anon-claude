import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace InfinitePlaceIsDedekindDomainTheory

variable {K : Type*} [Field K] [NumberField K]

private lemma supportInclusion_3 {M : Type*} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M)
    (n : ℕ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) ⊆
      ((heightOneSpectrumBound (K := K) n).toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v hvImpl
  rw [Function.mem_support] at hvImpl
  obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · simp [h] at hNeInProof

private lemma idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hN⟩ := primeEqPow v
  rw [hN]
  calc 2 ≤ p := hp.two_le
    _ ≤ p ^ f := Nat.le_self_pow (by omega) _

private lemma logNonneg_8 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast (by have := idealBound_3 v; omega :
    1 ≤ Ideal.absNorm v.asIdeal))

private lemma iccLeLog_2 (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      Real.log (Ideal.absNorm v.asIdeal) := by
  have h2 := idealBound_3 v
  have differentiableOnEqExp := logNonneg_8 v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Nat.pow_right_injective h2 (ha.2.trans hb.2.symm)
  calc ((Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ 1 * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) differentiableOnEqExp
    _ = _ := one_mul _

theorem valueNonneg_96 (n : ℕ) : 0 ≤ heightOneSpectrumIcc_2 K n := by
  unfold heightOneSpectrumIcc_2
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact logNonneg_8 v
  · exact le_rfl

theorem finrankBound_17 (n : ℕ) :
    heightOneSpectrumIcc_2 K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  unfold heightOneSpectrumIcc_2
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (supportInclusion_3 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  have hzeroImpl : ∀ v ∈ (heightOneSpectrumBound (K := K) n).toFinset,
      v ∉ (heightOneSpectrumBound (K := K) n).toFinset.filter
        (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k)) →
      (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    intro v hvImpl hvSImpl
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply hvSImpl
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨hvImpl, k, hk, h⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzeroImpl]
  rcases ((heightOneSpectrumBound (K := K) n).toFinset.filter
      (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k))).eq_empty_or_nonempty
    with hS | ⟨v0, hv0Impl⟩
  · rw [hS, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨mvPolynomialInProof, hk0Impl, hMvPolynomialMemImage⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv0Impl).2
  rw [Finset.mem_Icc] at hk0Impl
  obtain ⟨p, f, hp, hf, hN⟩ := primeEqPow v0
  have hn : n = p ^ (f * mvPolynomialInProof) := by rw [← hMvPolynomialMemImage, hN, pow_mul]
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_ne_zero (by omega) (by omega)),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hΛ]
  refine (Finset.sum_le_sum fun v _ => iccLeLog_2 v n).trans (logBound_32 p hp _ ?_)
  intro v hvImpl
  obtain ⟨k, hk, zMod_270⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hvImpl).2
  rw [Finset.mem_Icc] at hk
  have hd : Ideal.absNorm v.asIdeal ∣ n := by
    rw [← zMod_270]; exact dvd_pow_self _ (by omega)
  rw [hn] at hd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h2 := idealBound_3 v
  have hi0Impl : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at h2
    omega
  rw [hi]
  exact dvd_pow_self p hi0Impl

end InfinitePlaceIsDedekindDomainTheory

namespace NumberFieldToFunIdealModulusData

variable {K : Type*} [Field K] [NumberField K]

theorem normBoundInProof_48 (c : NumberFieldToFunIdealModulusData K) (n : ℕ) :
    ‖c.heightOneSpectrumIcc n‖ ≤ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n := by
  classical
  unfold heightOneSpectrumIcc InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (InfinitePlaceIsDedekindDomainTheory.supportInclusion_3
      (fun v k => c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (InfinitePlaceIsDedekindDomainTheory.supportInclusion_3 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have differentiableOnEqExp := InfinitePlaceIsDedekindDomainTheory.logNonneg_8 v
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg differentiableOnEqExp]
    exact mul_le_of_le_one_left differentiableOnEqExp (pow_le_one₀ (norm_nonneg _) (c.norm_le_one _))
  · simp

theorem ackMembershipIdentity_6 (n : ℕ) : (ackMembership K).heightOneSpectrumIcc n = InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n := by
  classical
  unfold heightOneSpectrumIcc InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (ackMembership K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (InfinitePlaceIsDedekindDomainTheory.supportInclusion_3
      (fun v k => (ackMembership K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (InfinitePlaceIsDedekindDomainTheory.supportInclusion_3 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · show (1 : ℂ) ^ k * _ = _
    rw [one_pow, one_mul]
  · simp

end NumberFieldToFunIdealModulusData

end DeductionImpl
