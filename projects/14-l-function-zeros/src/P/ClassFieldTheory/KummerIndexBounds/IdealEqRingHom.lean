import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.KummerIndexBounds.ToFunIdentity
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma isMaximalLeQ (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have hq0Impl : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal hq0Impl, hq.2⟩

private lemma multisetEqZero_2 (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (isMaximalLeQ I q hI hq).2

private lemma xEqY_88 (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have hnfImpl : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (isMaximalLeQ X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (isMaximalLeQ Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, hnfImpl]

private lemma mvPolynomialEqValue (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ CoeffCondition_14 K S A ∧ DeductionCondition K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have hAevalGtElim : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime hAevalGtElim hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (isMaximalLeQ I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
      (Ideal.le_of_dvd hQa)
  refine ⟨((normalizedFactors I).filter (· ∈ S)).prod,
    ((normalizedFactors I).filter (fun a => ¬ a ∈ S)).prod, ?_, ?_, ?_⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self hI]
  · intro Q hQ hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) Q hQ hle
    exact (Multiset.mem_filter.mp ha).2
  · intro p hp hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) p (hS p hp) hle
    exact (Multiset.mem_filter.mp ha).2 hp

omit [NumberField K] in
private lemma aNeBot (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma multisetIdentity_5 (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hIEqMul : I = A * B) (hA : CoeffCondition_14 K S A) (hB : DeductionCondition K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨hA0Impl, hB0⟩ := aNeBot A B (hIEqMul ▸ hI)
  split_ifs with hqS
  · exact multisetEqZero_2 B q (hB q hqS)
  · rw [hIEqMul, normalizedFactors_mul hA0Impl hB0, Multiset.count_add,
      multisetEqZero_2 A q (fun h => hqS (hA q hq h)), zero_add]

private lemma zMemM (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, ArtinReciprocity.NormIndex.finInf K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases hz0Impl : z = 0
  · rw [hz0Impl]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, hmqImpl⟩ := isMaximalLeQ m q hm hq
    have hqS := hsupp q hqm hmqImpl
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have hq0Impl : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q hqS))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hq0Impl) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q hqS).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem idealEqRingHom_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (hclImpl : ArtinReciprocity.NormIndex.IdealSpanCondition_4 K (· ∈ S)) (d : NumberFieldToFunIdealModulusData K) (hRealEqTrue : d.infinitePlaceIsReal = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, ArtinReciprocity.NormIndex.finInf K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ subgroupInProof_54 K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ subgroupInProof_54 K n S k,
      IdealCoeffConditionCondition K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → DeductionCondition K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := toFunIdentity_6 d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), DeductionCondition K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have hNeInProof : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hspanImpl : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hptImpl : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → DeductionCondition K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have hValuationIdentity : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (hNeInProof r hr) * (Units.mk0 (s : K) (hNeInProof s hs))⁻¹ ∧
        (v : K) * (s : K) = (r : K) := by
    intro v
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (v : K)
    have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact v.ne_zero h
      · exact hs (RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨r, s, hr, hs, ?_, h⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [eq_mul_inv_iff_mul_eq₀ (hNeInProof _ hs)]
    exact h
  have hvalImpl : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), DeductionCondition K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ CoeffCondition_14 K S A) ∧
        (δ (Units.mk0 (x : K) (hNeInProof x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := mvPolynomialEqValue S hS _ (hspanImpl x hx)
    exact ⟨B, hB, (aNeBot A B (hAB ▸ hspanImpl x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have hkerImpl : subgroupInProof_54 K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have hpowImpl : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (hNeInProof x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, hvImpl⟩ := hvalImpl x hx
        ext
        rw [Units.val_pow_eq_pow_val, hvImpl, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, hvImpl, -⟩ := hValuationIdentity v
      rw [powMonoidHom_apply, map_pow, hvImpl, map_mul, map_inv, mul_pow, inv_pow, hpowImpl r hr,
        hpowImpl s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have hZModIdentity_26 : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold subgroupInProof_43 at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (ArtinReciprocity.NormIndex.powIff p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! singleInProof_6 depGtSubring hxf hyf singleInProof_52 singleInProof_53 using hZModIdentity_26
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases hSe : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := hValuationIdentity γ
          exact ⟨s, hs, by simp [hSe], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = depGtSubring p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨singleInProof_6 p, by rw [mul_comm]; exact singleInProof_52 p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨expInProof_15, hwa⟩ := ha
              obtain ⟨wbImpl, hwb⟩ := hb
              refine ⟨expInProof_15 + wbImpl, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨expInProof_15, hwa⟩ := ha
              refine ⟨c * expInProof_15, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have hAdjoinMembership : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : depGtSubring p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right hAdjoinMembership
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, boundedDegree_140, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp hspImpl
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem hspImpl htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s boundedDegree_140⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (hNeInProof s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * depGtSubring p = s * singleInProof_6 p := by
        intro p hp
        have h1 := singleInProof_52 p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((depGtSubring p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * singleInProof_6 p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have hPowEqBy_650 : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * depGtSubring p ∈ p ^ k := by
          have e : (w - s) * depGtSubring p = s * (singleInProof_6 p - depGtSubring p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (singleInProof_53 p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have hwmImpl : w - s ∈ d.modulus :=
        zMemM S k d.modulus d.hModulusNeBot hsupp hk _ hPowEqBy_650
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (hptImpl s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨y1Impl, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have hprodImpl : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, hRealEqTrue, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ hwmImpl) ha
      have h1 := hprodImpl w hr0 hwa
      have h2 := hprodImpl s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have hdmemInProof : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (hNeInProof x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (hptImpl x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (hNeInProof w hr0) * (Units.mk0 (s : K) (hNeInProof s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (hNeInProof s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [hdmemInProof w hr0 hrS, hdmemInProof s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, hvImpl, hrs⟩ := hValuationIdentity u
      obtain ⟨endInProof, hbasisInr, hSubalgebraEqBy_9, ⟨NumberFieldFinrankCondition_4, hQuadraticMap_2, hAr⟩, hVrEqExp⟩ := hvalImpl r hr
      obtain ⟨BsImpl, hBs, hValueNonneg_72, ⟨As, hRexpNonneg, hAs⟩, hvs⟩ := hvalImpl s hs
      have hB : endInProof = BsImpl := by
        apply xEqY_88 endInProof BsImpl hSubalgebraEqBy_9 hValueNonneg_72
        intro q hq
        rw [multisetIdentity_5 S _ NumberFieldFinrankCondition_4 endInProof (hspanImpl r hr) hQuadraticMap_2 hAr hbasisInr q hq,
          multisetIdentity_5 S _ As BsImpl (hspanImpl s hs) hRexpNonneg hAs hBs q hq]
        split_ifs with hqS
        · rfl
        · have hLogBound_46 : u ∈ ArtinReciprocity.NormIndex.subgroupInProof_20 K q 0 := by
            unfold ArtinReciprocity.NormIndex.subgroupInProof_31 at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, hqS⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (ArtinReciprocity.NormIndex.powIff q 0 u).mp hLogBound_46
          have hx0 : x ≠ 0 := fun h => hx (h ▸ q.zero_mem)
          have hy0 : y ≠ 0 := fun h => hy (h ▸ q.zero_mem)
          have hint : r * y = s * x := by
            apply RingOfIntegers.coe_injective
            rw [map_mul, map_mul]
            linear_combination (-(y : K)) * hrs + (s : K) * hxy
          have h := congrArg
            (fun z => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
            hint
          simp only [← Ideal.span_singleton_mul_span_singleton] at h
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (hspanImpl r hr) (hspanImpl y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (hspanImpl s hs) (hspanImpl x hx0),
            Multiset.count_add, Multiset.count_add,
            multisetEqZero_2 (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            multisetEqZero_2 (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [hvImpl, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [hVrEqExp, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ hkerImpl, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, hJImpl, hab, hJSubsetIci⟩ := hclImpl I hI
  have hu : ((Units.mk0 (b : K) (hNeInProof b hb) * (Units.mk0 (a : K) (hNeInProof a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (hNeInProof a ha) _
  rw [hρ I J a b _ hI hJImpl ha hJSubsetIci hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨MatrixFrameConeData, hOneLePow, hHsuppLeTrans, ⟨PrimeValuationSubringCondition, hModulus_5, hAa⟩, hva⟩ := hvalImpl a ha
  obtain ⟨BbImpl, hBBound_6, hModulus_2, ⟨Ab, hModulus_4, hAb⟩, hvb⟩ := hvalImpl b hb
  have hBI : MatrixFrameConeData * I = BbImpl := by
    apply xEqY_88 _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim hHsuppLeTrans hI) hModulus_2
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hHsuppLeTrans hI, Multiset.count_add,
      multisetIdentity_5 S _ PrimeValuationSubringCondition MatrixFrameConeData (hspanImpl a ha) hModulus_5 hAa hOneLePow q hq,
      multisetIdentity_5 S _ Ab BbImpl (hspanImpl b hb) hModulus_4 hAb hBBound_6 q hq]
    split_ifs with hqS
    · rw [multisetEqZero_2 I q (hIS q hqS)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hspanImpl a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (hspanImpl b hb) hJImpl, Multiset.count_add,
        Multiset.count_add, multisetEqZero_2 J q (fun h => hqS (hJSubsetIci q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun MatrixFrameConeData ≠ 0 := fun h => ((d.eq_zero_iff MatrixFrameConeData hHsuppLeTrans).mp h) (hcop MatrixFrameConeData hOneLePow)
  rw [mul_comm (d.toFun MatrixFrameConeData), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
