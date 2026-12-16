import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.ExistsNhdsWithinIoi
import P.ClassFieldTheory.ArtinReciprocity.ValuationBoundIffIdeal
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal
import P.ClassFieldTheory.ArtinReciprocity.TendstoInvNhdsGTZeroTendstoNhdsWithinOfTendstoNhdsOfEventuallyWithin

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem subgroupIff_5 {G : Type*} [Group G] (g : G) {d : ℕ}
    (hd : d ∣ orderOf g) (k : ℕ) : g ^ k ∈ Subgroup.zpowers (g ^ d) ↔ d ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    have h1 : g ^ ((k : ℤ) - (d : ℤ) * j) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hj, mul_inv_cancel]
    have h2 : ((orderOf g : ℕ) : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have h3 : (d : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := (Int.natCast_dvd_natCast.mpr hd).trans h2
    have h4 : (d : ℤ) ∣ (k : ℤ) := by
      have := h3.add (dvd_mul_right (d : ℤ) j)
      simpa using this
    exact Int.natCast_dvd_natCast.mp h4
  · rintro ⟨e, rfl⟩
    rw [pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) e

private theorem prodMemOrderOf {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) : ∏ ℓ ∈ U, ℓ ∣ orderOf g :=
  (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)

private theorem subgroupIff_7 {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) (k : ℕ) :
    g ^ k ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ) ↔ ∀ ℓ ∈ U, g ^ k ∈ Subgroup.zpowers (g ^ ℓ) := by
  have hℓ : ∀ ℓ ∈ U, ℓ ∣ orderOf g := fun ℓ h => Nat.dvd_of_mem_primeFactors (hU h)
  rw [subgroupIff_5 g (prodMemOrderOf g U hU)]
  constructor
  · intro h ℓ h'
    exact (subgroupIff_5 g (hℓ ℓ h') k).mpr ((Finset.dvd_prod_of_mem _ h').trans h)
  · intro h
    exact Finset.prod_primes_dvd k (fun ℓ h' => (Nat.prime_of_mem_primeFactors (hU h')).prime)
      (fun ℓ h' => (subgroupIff_5 g (hℓ ℓ h') k).mp (h ℓ h'))

private theorem primeFactorsPos {r : ℕ} (hr : 0 < r) :
    0 < ∑ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) := by
  have hpos : ∀ ℓ ∈ r.primeFactors, (0 : ℝ) < ℓ := fun ℓ h =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have key : ∀ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) =
      (r : ℝ) * ((∏ ℓ ∈ U, (-(1 / (ℓ : ℝ)))) * ∏ ℓ ∈ r.primeFactors \ U, (1 : ℝ)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : ∏ ℓ ∈ U, ℓ ∣ r :=
      (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)
    have hNeInProof : ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (hpos ℓ (hU h)).ne'
    rw [Nat.cast_div hd hNeInProof, Nat.cast_prod, Finset.prod_const_one, mul_one, Finset.prod_neg,
      Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  refine mul_pos (Nat.cast_pos.mpr hr) (Finset.prod_pos fun ℓ h => ?_)
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have : 1 / (ℓ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private theorem existsNhdsWithinIoi_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (D : Subgroup Gal(M/K))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (isDedekindDomainHeightOneSpectrum_8 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ IdealIsMaximalCondition K M v.asIdeal) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ D}.primeIdealZetaSum s -
        (Nat.card D : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  have : D.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨C, hC⟩ := existsNhdsWithinIoi (K := K) (F := IntermediateField.fixedField D) hm
  have hsetImpl : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ D} =
      AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K (IntermediateField.fixedField D) m := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (valuationBoundIffIdeal hab D v.isMaximal (isDedekindDomainHeightOneSpectrum_8 v h1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (valuationBoundIffIdeal hab D v.isMaximal (isDedekindDomainHeightOneSpectrum_8 v h1)).mpr h2⟩
  have hdegImpl : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) =
      (Nat.card Gal(M/K) : ℝ) := by
    rw [← IntermediateField.finrank_fixedField_eq_card D, IsGalois.card_aut_eq_finrank K M,
      ← Module.finrank_mul_finrank K (IntermediateField.fixedField D) M]
    push_cast
    ring
  refine ⟨(Nat.card D : ℝ) * C, hC.mono fun s hs => ?_⟩
  rw [hsetImpl, ← hdegImpl]
  have : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) *
        (AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
      (Nat.card D : ℝ) * Real.log (1 / (s - 1)) =
      (Nat.card D : ℝ) * ((Module.finrank K (IntermediateField.fixedField D) : ℝ) *
        (AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))) := by ring
  rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem isMaximalEqPow {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (g : Gal(M/K))
    {𝔞 : Ideal (𝓞 K)} (hValuationSubringBound : 𝔞 ≠ ⊥) :
    ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ IsCoprime q 𝔞 ∧ ¬ IdealIsMaximalCondition K M q ∧
      ∃ u : ℕ, Nat.Coprime u (orderOf g) ∧ valuationBound_3 K M q = g ^ u := by
  classical
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨R, hR⟩ := NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := M)
  set m : Ideal (𝓞 K) := 𝔞 * ∏ p ∈ R, p with hMulEqUnits
  have hAevalDistinct_5 : ∀ p ∈ R, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm : m ≠ ⊥ := by
    rw [hMulEqUnits, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨hValuationSubringBound, ?_⟩
    rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨p, hp, h0⟩
    exact hAevalDistinct_5 p hp h0
  have isDedekindDomainHeightOneSpectrum_8 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ IdealIsMaximalCondition K M v.asIdeal := by
    intro v hvImpl hrv
    have aevalPderiv_4 : v.asIdeal ∈ R := (hR _).2 ⟨v.isMaximal, hrv⟩
    have hle : m ≤ v.asIdeal :=
      Ideal.le_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Ideal (𝓞 K) => p) aevalPderiv_4) 𝔞)
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at hvImpl
    exact v.isMaximal.ne_top hvImpl
  by_contra hNeInProof
  have hT : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers g →
      ∃ ℓ ∈ (orderOf g).primeFactors, valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
    intro v hvImpl hC
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hC
    apply hNeInProof
    refine ⟨v.asIdeal, v.isMaximal, hvImpl.of_mul_right_left, isDedekindDomainHeightOneSpectrum_8 v hvImpl, k, ?_, hk.symm⟩
    refine Nat.coprime_of_dvd fun ℓ hℓ hPowNePowNeZero hMulBound_27 =>
      h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hMulBound_27, hr.ne'⟩) ?_
    rw [← hk]
    exact (subgroupIff_5 g hMulBound_27 k).mpr hPowNePowNeZero
  have hsub : ∀ U ∈ (orderOf g).primeFactors.powerset, U ⊆ (orderOf g).primeFactors :=
    fun U hU => Finset.mem_powerset.mp hU
  choose C hC using fun U : Finset ℕ =>
    existsNhdsWithinIoi_2 hab (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) hm isDedekindDomainHeightOneSpectrum_8
  have hzeroImpl : ∀ s : ℝ, 1 < s → ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
        valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s = 0 := by
    intro s hs
    have hsum := AlgebraMapCondition_5.summableGtIdeal K hs
    have e : ∀ U : Finset ℕ, Set.primeIdealZetaSum {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
        IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} s =
        ∑' v, Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
          (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v := fun U =>
      tsum_subtype _ (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
    simp_rw [e, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun U _ => (hsum.indicator _).mul_left _]
    refine (tsum_congr fun v => ?_).trans tsum_zero
    by_cases hvImpl : IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers g
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hvImpl.2
      obtain ⟨primesInProof_25, hPowIdentity_40, hmem⟩ := hT v hvImpl.1 hvImpl.2
      have htermImpl : ∀ U ∈ (orderOf g).primeFactors.powerset,
          (-1 : ℝ) ^ U.card * Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
            (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v =
          ((∏ ℓ ∈ U, (-(if valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) then (1 : ℝ) else 0))) *
            ∏ ℓ ∈ (orderOf g).primeFactors \ U, (1 : ℝ)) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
        intro U hU
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole, Set.indicator_apply]
        have hiff : v ∈ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
            valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} ↔
            ∀ ℓ ∈ U, valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
          have hk' : valuationBound_3 K M v.asIdeal = g ^ k := hk.symm
          show (IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) ↔ _
          rw [hk']
          exact (and_iff_right hvImpl.1).trans (subgroupIff_7 g U (hsub U hU) k)
        by_cases hallImpl : ∀ ℓ ∈ U, valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ)
        · rw [ite_eq_left (hiff.mpr hallImpl), ite_eq_left hallImpl]
          ring
        · rw [ite_eq_right (fun h => hallImpl (hiff.mp h)), ite_eq_right hallImpl]
          ring
      rw [Finset.sum_congr rfl htermImpl, ← Finset.sum_mul, ← Finset.prod_add]
      rw [Finset.prod_eq_zero hPowIdentity_40 (by rw [ite_eq_left hmem]; ring), zero_mul]
    · refine Finset.sum_eq_zero fun U hU => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      rintro ⟨h1, h2⟩
      refine hvImpl ⟨h1, ?_⟩
      exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)) h2
  have logHeightLeFinrank : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), s ∈ Set.Ioi 1 ∧
      ∀ U ∈ (orderOf g).primeFactors.powerset,
        |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
          (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))| ≤ C U :=
    eventually_mem_nhdsWithin.and ((Filter.eventually_all_finset _).2 fun U _ => hC U)
  have hcard : ∀ U ∈ (orderOf g).primeFactors.powerset,
      Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) = orderOf g / ∏ ℓ ∈ U, ℓ := by
    intro U hU
    rw [Nat.card_zpowers, orderOf_pow_of_dvd _ (prodMemOrderOf g U (hsub U hU))]
    exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (Nat.prime_of_mem_primeFactors (hsub U hU h)).ne_zero
  have hc : 0 < ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) := by
    have hs : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) =
        ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        ((orderOf g / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun U hU => by rw [hcard U hU]
    rw [hs]
    exact primeFactorsPos hr
  have hle := AlgebraMapCondition_5.aLeB_17
    (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) 0
    (∑ U ∈ (orderOf g).primeFactors.powerset, C U) (logHeightLeFinrank.mono fun s ⟨hs, hb⟩ => by
      have h0 := hzeroImpl s hs
      have hidImpl : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))) =
          (Nat.card Gal(M/K) : ℝ) * (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
              valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s) -
          (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [h0, mul_zero, zero_sub] at hidImpl
      have habs := Finset.abs_sum_le_sum_abs (fun U => (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))))
        (orderOf g).primeFactors.powerset
      rw [hidImpl, abs_neg] at habs
      have hb' : ∑ U ∈ (orderOf g).primeFactors.powerset, |(-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ valuationBound_3 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1)))| ≤
          ∑ U ∈ (orderOf g).primeFactors.powerset, C U := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hb U hU
      have := le_abs_self ((∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)))
      linarith)
  linarith

end

end ArtinReciprocity

end DeductionImpl
