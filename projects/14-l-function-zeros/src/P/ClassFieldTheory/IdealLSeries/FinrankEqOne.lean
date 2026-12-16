import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity
import P.ClassFieldTheory.IdealLSeries.LogBound

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex Filter Topology

noncomputable section

open scoped Classical

private def submoduleInProof_2 (a : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a n / (n : ℝ) ^ t

private lemma lSeriesEqSubmodule (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    LSeries.term (fun n ↦ (a n : ℂ)) (t : ℂ) n = ((submoduleInProof_2 a t n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [submoduleInProof_2]
  · rw [LSeries.term_of_ne_zero hn, submoduleInProof_2, if_neg hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    norm_cast

private lemma lSeriesEqSubmodule_2 (a : ℕ → ℝ) (t : ℝ) :
    LSeries (fun n ↦ (a n : ℂ)) (t : ℂ) = ((∑' n, submoduleInProof_2 a t n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr (fun n ↦ lSeriesEqSubmodule a t n)

private lemma dedekindZetaEqExp_4 (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    ‖dedekindZeta K t‖ =
      Real.exp (∑' n, submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n) t n) := by
  rw [InfinitePlaceIsDedekindDomainTheory.dedekindZetaEqExp (by simpa using ht)]
  have hf : (fun n : ℕ ↦ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) / (Real.log n : ℂ)) =
      fun n ↦ ((InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  rw [hf, lSeriesEqSubmodule_2, Complex.norm_exp_ofReal]

private lemma logBound_506 (K : Type) [Field K] [NumberField K] (n : ℕ) :
    InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n ≤ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log 2 := by
  have h0 := InfinitePlaceIsDedekindDomainTheory.valueNonneg_96 (K := K) n
  have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Real.log n = 0 := by
      interval_cases n <;> simp
    rw [this, div_zero]
    exact div_nonneg h0 hl2Impl.le
  · exact div_le_div_of_nonneg_left h0 hl2Impl (Real.log_le_log two_pos (by exact_mod_cast hn))

private lemma summableSubmodule (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    Summable (submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n) t) := by
  have hs : Summable (submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n) t) := by
    have h1 := InfinitePlaceIsDedekindDomainTheory.lSeriesSummable_2 (K := K) (s := (t : ℂ)) (by simpa using ht)
    unfold LSeriesSummable at h1
    rw [show LSeries.term (fun n ↦ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ)) (t : ℂ) =
      fun n ↦ ((submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n) t n : ℝ) : ℂ) from
        funext (lSeriesEqSubmodule _ t)] at h1
    exact Complex.summable_ofReal.mp h1
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hs.div_const (Real.log 2))
  · unfold submoduleInProof_2
    split_ifs
    · exact le_rfl
    · exact div_nonneg (div_nonneg (InfinitePlaceIsDedekindDomainTheory.valueNonneg_96 (K := K) n)
        (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  · unfold submoduleInProof_2
    split_ifs
    · simp
    · rw [div_right_comm (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n) ((n : ℝ) ^ t)]
      exact div_le_div_of_nonneg_right (logBound_506 K n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma idealBound_3 (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := InfinitePlaceIsDedekindDomainTheory.primeEqPow v
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private lemma iccLeLog_2 (N n : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 1 ≤ t) (hn : n ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, if N ^ k = n then Real.log N else 0) / Real.log n / (n : ℝ) ^ t ≤
      if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0 := by
  by_cases hr : n ∈ Set.range (fun k : ℕ ↦ N ^ k)
  · rw [if_pos hr]
    obtain ⟨k₀, hk₀⟩ := hr
    subst hk₀
    beta_reduce at hn ⊢
    have hinj := Nat.pow_right_injective hN
    have key : ∀ k : ℕ, (N ^ k = N ^ k₀ ↔ k = k₀) := fun k ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    have hLogBound_38 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hsum : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) ≤
        Real.log N := by
      simp only [key]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact hLogBound_38
    have hRangeEqSumNonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [hLogBound_38]
    have hpos : (0 : ℝ) < ((N ^ k₀ : ℕ) : ℝ) := by
      have : 0 < N ^ k₀ := Nat.pos_of_ne_zero hn
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk
    · simp
    · have hle : Real.log N ≤ Real.log ((N ^ k₀ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast Nat.le_self_pow hk.ne' N)
      have h1 : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) /
          Real.log ((N ^ k₀ : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hsum.trans hle) (Real.log_natCast_nonneg _)
      have h2 : ((N ^ k₀ : ℕ) : ℝ) ≤ ((N ^ k₀ : ℕ) : ℝ) ^ t := by
        calc ((N ^ k₀ : ℕ) : ℝ) = ((N ^ k₀ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) ht
      calc _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) ^ t :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le t)
        _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) := one_div_le_one_div_of_le hpos h2
  · rw [if_neg hr, Finset.sum_eq_zero (fun k _ ↦ if_neg (fun h ↦ hr ⟨k, h⟩))]
    simp

private lemma summableMemRange (N : ℕ) (hN : 2 ≤ N) :
    Summable (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) := by
  have hinj : Function.Injective (fun k : ℕ ↦ N ^ k) := Nat.pow_right_injective hN
  refine (hinj.summable_iff (f := fun n : ℕ ↦
    if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) (fun x hx ↦ if_neg hx)).mp ?_
  have hfunImpl : (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) ∘
      (fun k : ℕ ↦ N ^ k) = fun k ↦ (1 / (N : ℝ)) ^ k := by
    funext k
    simp only [Function.comp_apply]
    rw [if_pos ⟨k, rfl⟩]
    push_cast
    rw [one_div_pow]
  rw [hfunImpl]
  have inlInr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  exact summable_geometric_of_lt_one (by positivity) ((div_lt_one inlInr).mpr hN1)

private def evalInProof_2 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private def logHeightBound (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, if n ∈ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) then 1 / (n : ℝ) else 0

private lemma summableInProof_16 (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Summable (logHeightBound K S) := by
  unfold logHeightBound
  exact summable_sum fun v _ ↦ summableMemRange _ (idealBound_3 K v)

private lemma evalNonnegInProof (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) : 0 ≤ evalInProof_2 K S n :=
  Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private lemma submoduleNonneg_11 (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (n : ℕ) :
    0 ≤ submoduleInProof_2 (fun n ↦ evalInProof_2 K S n / Real.log n) t n := by
  unfold submoduleInProof_2
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg (evalNonnegInProof K S n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma submoduleBound_71 (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    submoduleInProof_2 (fun n ↦ evalInProof_2 K S n / Real.log n) t n ≤ logHeightBound K S n := by
  unfold submoduleInProof_2
  split_ifs with hn
  · exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  · unfold evalInProof_2 logHeightBound
    beta_reduce
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_le_sum fun v _ ↦ iccLeLog_2 _ n (idealBound_3 K v) t ht hn


private lemma centerInvariant (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, d * (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n - evalInProof_2 K S n) ≤ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 M n)
    (t : ℝ) (ht : 1 < t) :
    d * (∑' n, submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n) t n) - d * ∑' n, logHeightBound K S n ≤
      ∑' n, submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 M n / Real.log n) t n := by
  have hK := summableSubmodule K t ht
  have hM := summableSubmodule M t ht
  have hE : Summable (submoduleInProof_2 (fun n ↦ evalInProof_2 K S n / Real.log n) t) :=
    Summable.of_nonneg_of_le (submoduleNonneg_11 K S t) (submoduleBound_71 K S t ht.le) (summableInProof_16 K S)
  have algebraMapInProof_155 := hasSum_le (submoduleBound_71 K S t ht.le) hE.hasSum (summableInProof_16 K S).hasSum
  have htermImpl : ∀ n, d * (submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n) t n -
      submoduleInProof_2 (fun n ↦ evalInProof_2 K S n / Real.log n) t n) ≤
      submoduleInProof_2 (fun n ↦ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 M n / Real.log n) t n := by
    intro n
    unfold submoduleInProof_2
    split_ifs with hn
    · simp
    · calc d * (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n / Real.log n / (n : ℝ) ^ t -
            evalInProof_2 K S n / Real.log n / (n : ℝ) ^ t) =
            d * (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n - evalInProof_2 K S n) / Real.log n / (n : ℝ) ^ t := by ring
        _ ≤ InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 M n / Real.log n / (n : ℝ) ^ t :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h n)
            (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  have hsum := hasSum_le htermImpl ((hK.hasSum.sub hE.hasSum).mul_left d) hM.hasSum
  have hmul := mul_le_mul_of_nonneg_left algebraMapInProof_155 hd
  rw [mul_sub] at hsum
  linarith

private lemma tendstoGtDedekindZetaResidue (L : Type) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ ↦ (s - 1) * ‖dedekindZeta L s‖) (𝓝[>] 1) (𝓝 (dedekindZeta_residue L)) := by
  have h1 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT L).norm
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos L).le] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  have hc : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hc, Complex.norm_of_nonneg (by linarith)]

theorem finrankEqOne_3 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : ∀ n : ℕ, (Module.finrank K M : ℝ) * (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n -
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 M n) :
    Module.finrank K M = 1 := by
  have hd1Impl : 0 < Module.finrank K M := Module.finrank_pos
  by_contra hNeInProof
  obtain ⟨C, hC, hineq⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t →
      C * ‖dedekindZeta K t‖ ^ Module.finrank K M ≤ ‖dedekindZeta M t‖ := by
    refine ⟨Real.exp (-((Module.finrank K M : ℝ) * ∑' n, logHeightBound K S n)), Real.exp_pos _,
      fun t ht ↦ ?_⟩
    rw [dedekindZetaEqExp_4 K t ht, dedekindZetaEqExp_4 M t ht, ← Real.exp_nat_mul,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [centerInvariant K M S _ (Nat.cast_nonneg _) h t ht])
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank K M = m + 2 := ⟨Module.finrank K M - 2, by omega⟩
  rw [hm] at hineq
  have hA : Tendsto (fun s : ℝ ↦ C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2)) (𝓝[>] 1)
      (𝓝 (C * dedekindZeta_residue K ^ (m + 2))) := ((tendstoGtDedekindZetaResidue K).pow _).const_mul _
  have hB : Tendsto (fun s : ℝ ↦ (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖)) (𝓝[>] 1)
      (𝓝 (0 * dedekindZeta_residue M)) := by
    refine Tendsto.mul ?_ (tendstoGtDedekindZetaResidue M)
    have hc : Continuous (fun s : ℝ ↦ (s - 1) ^ (m + 1)) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have logHeightLeFinrank : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) ≤
      (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    have h0 : 0 ≤ (s - 1) ^ (m + 2) := pow_nonneg (by linarith) _
    calc C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) =
          (s - 1) ^ (m + 2) * (C * ‖dedekindZeta K s‖ ^ (m + 2)) := by rw [mul_pow]; ring
      _ ≤ (s - 1) ^ (m + 2) * ‖dedekindZeta M s‖ := mul_le_mul_of_nonneg_left (hineq s hs') h0
      _ = (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by ring
  have hle := le_of_tendsto_of_tendsto hA hB logHeightLeFinrank
  have hpos : 0 < C * dedekindZeta_residue K ^ (m + 2) :=
    mul_pos hC (pow_pos (dedekindZeta_residue_pos K) _)
  rw [zero_mul] at hle
  linarith

end

end IicPrimeCardCondition
end DeductionImpl
