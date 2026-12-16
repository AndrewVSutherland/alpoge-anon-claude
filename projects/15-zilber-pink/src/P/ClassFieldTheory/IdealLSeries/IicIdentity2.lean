import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma idealBound_32 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := InfinitePlaceIsDedekindDomainTheory.primeEqPow v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

open scoped Classical in
private lemma iccIdentity_13 (σ : Gal(L/K)) (n : ℕ) :
    heightOneSpectrumIcc_4 σ n = ∑ v ∈ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold heightOneSpectrumIcc_4
  apply finsum_eq_sum_of_support_subset
  intro v hvImpl
  rw [Function.mem_support] at hvImpl
  obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hNeInProof with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h.1
  · exact absurd rfl hNeInProof

private lemma sumIdentity_724 (n : ℕ) :
    InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n = ∑ v ∈ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2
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

open scoped Classical in
private lemma toFinsetFilterEq_2 (σ : Gal(L/K)) (n B : ℕ) (hB : n ≤ B) :
    (idealAbsNorm_5 σ n : ℝ) = (((InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) B).toFinset.filter
      (fun v => v ∈ heightOneSpectrum_4 σ ∧ Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold idealAbsNorm_5
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ hB, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
private lemma iccEqIdeal (σ : Gal(L/K)) (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if v ∈ heightOneSpectrum_4 σ ∧ Ideal.absNorm v.asIdeal = n then Real.log n else 0) +
      ∑ k ∈ Finset.Ioc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons]
  congr 1
  simp only [pow_one, exists_eq_left]
  split_ifs with h1 h2 h2
  · rw [h1.1]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem valueNonneg_281 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ heightOneSpectrumIcc_4 σ n := by
  unfold heightOneSpectrumIcc_4
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem logIdentity_103 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    heightOneSpectrumIcc_4 σ p = (idealAbsNorm_5 σ p : ℝ) * Real.log p := by
  classical
  rw [iccIdentity_13, toFinsetFilterEq_2 σ p p le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iccEqIdeal σ p hp.one_lt.le v]
  have : (∑ k ∈ Finset.Ioc 1 p,
      if Ideal.absNorm v.asIdeal ^ k = p ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h.1 ▸ hp)
      omega
    · rfl
  rw [this, add_zero]

theorem logBound_287 (σ : Gal(L/K)) (n : ℕ) :
    (idealAbsNorm_5 σ n : ℝ) * Real.log n ≤ heightOneSpectrumIcc_4 σ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using valueNonneg_281 σ 0
  rw [iccIdentity_13, toFinsetFilterEq_2 σ n n le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [iccEqIdeal σ n hn v]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem iccIdentitySumIdentityLe (σ : Gal(L/K)) (n : ℕ) :
    heightOneSpectrumIcc_4 σ n ≤ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n := by
  classical
  rw [iccIdentity_13, sumIdentity_724]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem cardLeFinrank_15 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n := by
  have h1 := iccIdentitySumIdentityLe σ n
  have h2 := InfinitePlaceIsDedekindDomainTheory.finrankBound_17 (K := K) n
  have hG : (Nat.card Gal(L/K) : ℝ) = Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
  have hfr : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [hG, hfr]
  calc (Module.finrank K L : ℝ) * heightOneSpectrumIcc_4 σ n
      ≤ Module.finrank K L * (Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

private lemma idealIff_10 (v : HeightOneSpectrum (𝓞 K)) (x : ℝ) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ x ↔ Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · exact (Nat.le_floor_iff hx).symm
  · have h2 := idealBound_32 v
    rw [Nat.floor_of_nonpos hx.le]
    constructor
    · intro h
      have : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      linarith
    · intro h
      omega

theorem iicIdentity_2 (σ : Gal(L/K)) (x : ℝ) :
    (idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealAbsNorm_5 σ n : ℝ) := by
  classical
  set S := (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) ⌊x⌋₊).toFinset.filter (fun v => v ∈ heightOneSpectrum_4 σ)
    with hS
  have hc : idealAbsNorm_3 (heightOneSpectrum_4 σ) x = S.card := by
    unfold idealAbsNorm_3
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, hS, Finset.coe_filter,
      Set.Finite.mem_toFinset, idealIff_10]
    exact and_comm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [toFinsetFilterEq_2 σ n ⌊x⌋₊ (Finset.mem_Iic.mp hn), hS, Finset.filter_filter]
  · intro v hvImpl
    have hv' : v ∈ S := Finset.mem_coe.mp hvImpl
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv'.1)

end

end IicPrimeCardCondition
end DeductionImpl
