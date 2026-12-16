import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.HasSumGtIdeal
import P.ClassFieldTheory.ArtinReciprocity.PrimeIdealZetaSumBound
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainStrictBound
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrumIdeal
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace SepUnivSummableNatRpowInvTheory

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain InfinitePlaceIsDedekindDomainTheory

private noncomputable def iocIdeal {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma iocIdealNonneg {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ iocIdeal n v := by
  unfold iocIdeal
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma iccEqIdeal {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + iocIdeal n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold iocIdeal
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma sumIdentity_359 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    heightOneSpectrumIcc_2 K n = ∑ v ∈ (heightOneSpectrumBound (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold heightOneSpectrumIcc_2
  apply finsum_eq_sum_of_support_subset
  intro v hvImpl
  rw [Function.mem_support] at hvImpl
  obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hNeInProof with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl hNeInProof

private lemma toFinsetFilterEq {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    heightOneSpectrumIdeal K n = (((heightOneSpectrumBound (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold heightOneSpectrumIdeal
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma logIdentity_143 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    heightOneSpectrumIcc_2 K n = heightOneSpectrumIdeal K n * Real.log n +
      ∑ v ∈ (heightOneSpectrumBound (K := K) n).toFinset, iocIdeal n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold heightOneSpectrumIcc_2 iocIdeal
    simp
  rw [sumIdentity_359, Finset.sum_congr rfl (fun v _ => iccEqIdeal n hn v),
    Finset.sum_add_distrib, toFinsetFilterEq n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma logBound_571 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    heightOneSpectrumIdeal K n * Real.log n ≤ heightOneSpectrumIcc_2 K n := by
  rw [logIdentity_143 n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (heightOneSpectrumBound (K := K) n).toFinset) =>
    iocIdealNonneg n v)
  linarith

theorem univStrictBound_3 (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set b : ℕ → ℝ := fun n => heightOneSpectrumIcc_2 M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (heightOneSpectrumIcc_2 M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [InfinitePlaceIsDedekindDomainTheory.dedekindZetaEqExp (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have hb0Impl : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (valueNonneg_96 n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le hb0Impl (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc heightOneSpectrumIcc_2 M n ≤ D * ArithmeticFunction.vonMangoldt n := finrankBound_17 n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := AlgebraMapCondition_5.hasSumGtIdeal (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := hb0Impl 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := hb0Impl 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have differentiableOnEqExp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hkeyImpl := logBound_571 (K := M) n
    unfold heightOneSpectrumIdeal at hkeyImpl
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ differentiableOnEqExp]
    exact hkeyImpl

end SepUnivSummableNatRpowInvTheory

end ArtinReciprocity

end DeductionImpl
