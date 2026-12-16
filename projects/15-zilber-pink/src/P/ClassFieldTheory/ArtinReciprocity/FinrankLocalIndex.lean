import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.ArtinReciprocity.LocalIndexLeSubgroup
import P.ClassFieldTheory.HerbrandQuotients.FinrankBound
import P.ClassFieldTheory.LocalNormIndex.FinrankLeLocalIndex2
import P.ClassFieldTheory.ArtinReciprocity.ExistsSubmoduleAlgebraMap
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

private lemma pNeBot_2 (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma boxIdentity_5 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ NormIndex.finInf K m p := by
  have hp0 : p ≠ ⊥ := pNeBot_2 K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have hcountImpl := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at hcountImpl
  exact hcountImpl

theorem finrankLocalIndex : NumberFieldIsGaloisCondition_5 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hValueNonneg_22 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / NormIndex.cardIdeal K M p ≤ NormIndex.localIndexImpl K M p k :=
    fun p hp => (NormIndex.finrankLeLocalIndex_2 hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using hValueNonneg_22
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have hBotDistinct_4 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact pNeBot_2 K p ((hR p).1 hp).1)
  have hByIdentity_567 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have hIsMaximalIdentity : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := hIsMaximalIdentity.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro isDedekindDomainHeightOneSpectrum_8
      have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hp, isDedekindDomainHeightOneSpectrum_8⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, hBotDistinct_4, hByIdentity_567, fun m hm hle => ?_⟩
  obtain ⟨T, hT, hHqp_2, hHqp⟩ := NormIndex.existsSubmoduleAlgebraMap (M := M) m hm
  set S := T ∪ NormIndex.valueEqZero_7 K m with hSdef
  have isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p :=
    fun p hp hr => hle.trans ((hByIdentity_567 p hp).2 hr)
  have G := NormIndex.localIndexLeSubgroup m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) isDedekindDomainHeightOneSpectrum_8 hHqp_2
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have derivationInProof_134 : NormIndex.IdealSpanCondition_4 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hJImpl, heq, hsupp⟩ := hHqp I hI
    exact ⟨J, a, b, ha, hb, hJImpl, heq, fun Q hQ isCoprimeIdeal_4 => Finset.mem_union_left _ (hsupp Q hQ isCoprimeIdeal_4)⟩
  have hByIdentity_430 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ NormIndex.finInf K m p := boxIdentity_5 K m p hm hp 1 (by rw [pow_one]; exact isDedekindDomainHeightOneSpectrum_8 p hp hr)
    unfold NormIndex.valueEqZero_7
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := NormIndex.finrankBound_56 hcyc S hS derivationInProof_134 hByIdentity_430 (NormIndex.finInf K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, NormIndex.localIndexImpl K M p (NormIndex.finInf K m p) with hΛ
  set X := ∏ p ∈ S, n / NormIndex.cardIdeal K M p with hX
  set I := (NormIndex.subgroupInProof_39 K M S (NormIndex.finInf K m)).relIndex (NormIndex.subgroupInProof_31 K S) with hI
  set h := cardQuotInProof K M m with hh
  set r := (infinitePlaceIsReal_2 K M).card with hr
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : IdealIsMaximalCondition K M p
    · have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p hValueEqZero_17
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ NormIndex.finInf K m p := by
        apply boxIdentity_5 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17))
      exact h1.trans h2
    · exact (NormIndex.finrankLeLocalIndex_2 hcyc p (hS p hp)).2 hpr _
  have hXPos : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := NormIndex.oneLeCardIdeal (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have hAddNeZero : 0 < 2 ^ r := pow_pos (by norm_num) _
  have hIdealEqPosOfNeZero_3 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le hXPos hCardEqMulLeMulLeft_2) hAddNeZero
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ hCardEqMulLeMulLeft_2
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key hIdealEqPosOfNeZero_3

end ArtinReciprocity

end DeductionImpl
