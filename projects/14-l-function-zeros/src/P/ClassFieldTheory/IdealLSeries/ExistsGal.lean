import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.CoeffEqOne
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal
import P.ClassFieldTheory.IdealLSeries.DifferentiableNeValuationIdentity
import P.ClassFieldTheory.IdealLSeries.MulEqExp
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepIdentity3

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem pMembership_14 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0Impl : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, modulusInProof_3⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, modulusInProof_3⟩
    · obtain ⟨ℓ, hℓ, modulusInProof_3⟩ := hb hb0Impl h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, modulusInProof_3⟩

private theorem aDivisibility_8 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (modulusInProof_3 : (ℓ : S) ∈ P) (hAsIdealIffValuation : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ modulusInProof_3) (P.mul_mem_left _ hAsIdealIffValuation)

private theorem existsPrimeIdeal {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : NumberFieldToFunIdealModulusData K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinReciprocity.IdealIsMaximalCondition K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := ArtinReciprocity.NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := K')
  have hR0Impl : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.hModulusNeBot
  have inlInr : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr hR0Impl)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp isDedekindDomainHeightOneSpectrum_8
    have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hp, isDedekindDomainHeightOneSpectrum_8⟩
    obtain ⟨ℓ, hℓ, hPrimeFactorsEqMemPrimeFactors⟩ :=
      pMembership_14 p hp.isPrime _ (hR0Impl p hValueEqZero_17) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hValueEqZero_17) _) inlInr hℓ,
      hPrimeFactorsEqMemPrimeFactors⟩
  · intro v hvImpl
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNeInProof
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le hNeInProof le_sup_left).symm
    have hv0Impl : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, hIdealInclusionEqDifPos⟩ := pMembership_14 v.asIdeal v.isPrime _ hv0Impl (Ideal.absNorm_mem _)
    have hPrimeFactorsEqMemPrimeFactors := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      aDivisibility_8 v.asIdeal v.isPrime ℓ _ hPrimeFactorsEqMemPrimeFactors.1 hIdealInclusionEqDifPos (hle (Ideal.absNorm_mem _))
    exact hvImpl ℓ (Nat.mem_primeFactors.mpr ⟨hPrimeFactorsEqMemPrimeFactors.1, dvd_mul_of_dvd_left hdvd _, inlInr⟩) hPrimeFactorsEqMemPrimeFactors.2.1

theorem existsGal (hr : NumberFieldIsGaloisCondition) (hhk : NumberFieldDifferentiableCondition)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : NumberFieldToFunIdealModulusData K) (c' : NumberFieldToFunIdealModulusData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → NumberFieldToFunIdealModulusData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (IicPrimeCardCondition.galInProof hr χ).toFun I)
    (hp : c'.CharZeroSchemeCondition) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).CharZeroSchemeCondition := by
  classical
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨T, hPowEqPolynomial, hModulus, hModulus_3⟩ := existsPrimeIdeal (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (NumberFieldToFunIdealModulusData.ackMembership K').heightOneSpectrumIcc n = ∑ χ ∈ IicPrimeCardCondition.submonoidDep K K', (d χ).heightOneSpectrumIcc n := by
    intro n hn
    rw [← submonoidDepIdentity hr hab c c' hc' d hd T hModulus n hn]
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have hk1Impl : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        hModulus_3 v fun ℓ hℓ hRangeNotMem => hn ℓ hℓ (by rw [← h]; exact dvd_pow hRangeNotMem hk1Impl)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => differentiableNeValuationIdentity hhk (d χ)
  choose A gam_3 hADistinct_2 hMvPolynomialIdentity_6 using fun χ : Gal(K'/K) →* ℂˣ => mulEqExp (d χ) T hPowEqPolynomial
  obtain ⟨A1, extInProof_46, hAckMembership, hAckMembership_3⟩ := mulEqExp (NumberFieldToFunIdealModulusData.ackMembership K') T hPowEqPolynomial
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).heightOneSpectrumIcc n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).heightOneSpectrumIcc) s :=
      (NumberFieldToFunIdealModulusData.lSeriesSummable (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have differentiableOnEqExp : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl2Impl, abs_of_pos (hl2Impl.trans_le differentiableOnEqExp),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hl2Impl differentiableOnEqExp
    · rw [norm_zero]
      exact norm_nonneg _
  have hidImpl : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).heightOneSpectrumIcc n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [hNeInProof χ, ↓reduceIte, one_mul]
      exact hMvPolynomialIdentity_6 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← NumberFieldToFunIdealModulusData.ackMembershipEqDedekindZeta (K := K') s, hAckMembership_3 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have hTendstoEqBy_12 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (extInProof_46.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := hTendstoEqBy_12.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((gam_3 χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← hidImpl x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact hAckMembership _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
