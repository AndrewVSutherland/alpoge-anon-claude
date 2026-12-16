import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrierEqIsDedekindDomain
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainHeightOneSpectrum
import P.ClassFieldTheory.ArtinReciprocity.HasSumGtIdeal
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.ArtinReciprocity.SumEqCard
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma lSeriesSummableLog_5 {L : Type} [Field L] [NumberField L]
    (c : NumberFieldToFunIdealModulusData L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.heightOneSpectrumIcc n / (Real.log n : ℂ)) s := by
  have h := NumberFieldToFunIdealModulusData.lSeriesSummable c hs
  unfold LSeriesSummable at *
  have hAlgebraMapNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.heightOneSpectrumIcc s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hAlgebraMapNeZero hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hAlgebraMapNeZero hl

open scoped Classical in
private lemma cardLeLog_5 (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)]
    [Fintype (QuotientCarrier K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (QuotientCarrier K M m) : ℝ) *
        ({v ∈ isDedekindDomainHeightOneSpectrum_4 K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : QuotientCarrier K M m →* ℂˣ, (toFunArithmeticFunction hm χ).heightOneSpectrumIcc n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (QuotientCarrier K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, quotientCarrierEqIsDedekindDomain hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with hGdef
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (QuotientCarrier K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [hGdef, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have hPosLogIdentity_2 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hne0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have hsetImpl : {v ∈ isDedekindDomainHeightOneSpectrum_4 K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hvImpl
      have := hne0 v
      have := hne1 v
      omega
    have differentiableOnEqExp : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [hsetImpl, Set.ncard_empty, differentiableOnEqExp]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v hvImpl
    rw [Function.mem_support] at hvImpl
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra submoduleZMod_125
    apply hvImpl
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply submoduleZMod_125
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have hLogEqLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ hLogEqLogPos]
  set P := T.filter (fun v ↦ v ∈ isDedekindDomainHeightOneSpectrum_4 K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have hIdealIdentity_59 : {v ∈ isDedekindDomainHeightOneSpectrum_4 K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [hIdealIdentity_59, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v hvImpl ↦ ?_
        rw [hP, Finset.mem_filter] at hvImpl
        obtain ⟨-, ⟨hv1, hv2Impl⟩, hOneIdentity_14⟩ := hvImpl
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨hOneIdentity_14, hv1, hv2Impl⟩, hOneIdentity_14]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ hPosLogIdentity_2 v

theorem cardLeLog_4 (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (QuotientCarrier K M m) : ℝ) * (isDedekindDomainHeightOneSpectrum_4 K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : QuotientCarrier K M m →* ℂˣ, Real.log ‖(toFunArithmeticFunction hm χ).lSeriesCoeff s‖ := by
  have := isCancelMulQuotientCarrier K M m
  have : Finite (QuotientCarrier K M m →* ℂˣ) := dualNumberPerm
  let := Fintype.ofFinite (QuotientCarrier K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have differentiableOnEqExp : ∀ χ : QuotientCarrier K M m →* ℂˣ, Real.log ‖(toFunArithmeticFunction hm χ).lSeriesCoeff s‖ =
      (LSeries (fun n ↦ (toFunArithmeticFunction hm χ).heightOneSpectrumIcc n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [NumberFieldToFunIdealModulusData.expIdentity_44 _ hs', Complex.norm_exp, Real.log_exp]
  have hSummableOfRealIdentity : ∀ χ ∈ (Finset.univ : Finset (QuotientCarrier K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (toFunArithmeticFunction hm χ).heightOneSpectrumIcc n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lSeriesSummableLog_5 _ hs'
  rw [finsum_congr differentiableOnEqExp, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum hSummableOfRealIdentity]
  have hsum := LSeriesSummable.sum hSummableOfRealIdentity
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (hasSumGtIdeal (isDedekindDomainHeightOneSpectrum_4 K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((hasSumGtIdeal (isDedekindDomainHeightOneSpectrum_4 K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (cardLeLog_5 hm n) (by positivity)

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
