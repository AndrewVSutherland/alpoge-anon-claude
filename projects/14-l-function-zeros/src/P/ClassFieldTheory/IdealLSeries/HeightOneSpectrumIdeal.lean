import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace InfinitePlaceIsDedekindDomainTheory

noncomputable def heightOneSpectrumIdeal (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := primeEqPow v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def iocIdeal_2 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma iocIdealNonneg_2 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ iocIdeal_2 n v := by
  unfold iocIdeal_2
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma iccEqIdeal_2 (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + iocIdeal_2 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold iocIdeal_2
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma sumIdentity_652 (n : ℕ) :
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

private lemma toFinsetFilterEq_3 (n : ℕ) (B : ℕ) (hB : n ≤ B) :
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

private lemma logIdentity_232 (n : ℕ) :
    heightOneSpectrumIcc_2 K n = heightOneSpectrumIdeal K n * Real.log n +
      ∑ v ∈ (heightOneSpectrumBound (K := K) n).toFinset, iocIdeal_2 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold heightOneSpectrumIcc_2 iocIdeal_2
    simp
  rw [sumIdentity_652, Finset.sum_congr rfl (fun v _ => iccEqIdeal_2 n hn v),
    Finset.sum_add_distrib, toFinsetFilterEq_3 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem keyUnfoldEq : heightOneSpectrumIdeal K 0 = 0 ∧ heightOneSpectrumIdeal K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → heightOneSpectrumIdeal K n = 0 := by
    intro n hn
    unfold heightOneSpectrumIdeal
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := idealBound_3 v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem logNonneg_73 (n : ℕ) :
    0 ≤ heightOneSpectrumIcc_2 K n - heightOneSpectrumIdeal K n * Real.log n ∧
      heightOneSpectrumIcc_2 K n - heightOneSpectrumIdeal K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [logIdentity_232 n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => iocIdealNonneg_2 n v
  · have h1 : 0 ≤ heightOneSpectrumIdeal K n * Real.log n :=
      mul_nonneg (by unfold heightOneSpectrumIdeal; positivity) (Real.log_natCast_nonneg n)
    linarith [finrankBound_17 (K := K) n]

theorem logIdentity_228 (p : ℕ) (hp : p.Prime) :
    heightOneSpectrumIcc_2 K p = heightOneSpectrumIdeal K p * Real.log p := by
  rw [logIdentity_232 p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), iocIdeal_2 p v = 0 := by
    intro v
    unfold iocIdeal_2
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem iicIdentity_4 (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, heightOneSpectrumIdeal K n = (idealAbsNorm_3 (K := K) Set.univ x : ℝ) := by
  classical
  set S := (heightOneSpectrumBound (K := K) ⌊x⌋₊).toFinset with hS
  have hc : idealAbsNorm_3 (K := K) Set.univ x = S.card := by
    unfold idealAbsNorm_3
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [toFinsetFilterEq_3 n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v hvImpl
    have hv' : v ∈ S := Finset.mem_coe.mp hvImpl
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
