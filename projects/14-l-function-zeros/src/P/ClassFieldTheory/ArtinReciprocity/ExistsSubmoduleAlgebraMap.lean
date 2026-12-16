import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem aNeIdeal {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (inlInr : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, hbIImpl, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hbIImpl)
  have hTripleAtLengthIdentity : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have hIdealIdentity_21 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, hJImpl⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hIdealIdentity_21)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
    exact hc0 hJImpl
  · rw [hJImpl, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [hJImpl]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem idealDistinct {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (inlInr : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ expSymElim : (Ideal R)⁰, ClassGroup.mk0 expSymElim = c :=
    fun c => ClassGroup.mk0_surjective c
  choose expSymElim hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (expSymElim c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine aNeIdeal N _ ?_ inlInr
    have := nonZeroDivisors.coe_ne_zero (expSymElim c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb hJImpl he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro LamAlgebraicNumbersCondition h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hJImpl c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem existsSubmoduleAlgebraMap (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p) ∧
    IdealSpanCondition_4 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ IdealSpanCondition_4 K (· ∈ T) := by
  classical
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hPNeBot_2 : ∀ p ∈ intermediateFieldFrame, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR0Impl p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set SubfieldAlgebraicIndependent_2 : Ideal (𝓞 K) := m * ∏ p ∈ intermediateFieldFrame, p with extInProof_15
  have hBotDistinct_9 : SubfieldAlgebraicIndependent_2 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, extInProof_15]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact hPNeBot_2 p hp
  set isLeftIsRight : Ideal (𝓞 M) := SubfieldAlgebraicIndependent_2.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have hNM0 : isLeftIsRight ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact hBotDistinct_9
  obtain ⟨toFinsetInProof_3, hIdealDistinct_23, hIdealDistinct_22⟩ := idealDistinct SubfieldAlgebraicIndependent_2 hBotDistinct_9
  obtain ⟨MatrixCondition_3, hMatrixConditionIdealDistinct_2, hMatrixConditionIdealDistinct⟩ := idealDistinct isLeftIsRight hNM0
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ SubfieldAlgebraicIndependent_2 ≤ p → ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((hR0Impl p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨toFinsetInProof_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    MatrixCondition_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1] at hPolynomialMemJ
      have hp0 : p ≠ ⊥ := fun h0 => (hIdealDistinct_23 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hPolynomialMemJ.2))
      have hmax : p.IsMaximal := hPolynomialMemJ.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hIdealDistinct_23 J hJImpl).2]
      exact sup_le hPolynomialMemJ.2 hN
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hPolynomialMemJ
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1] at hQ
      have hAevalGtElim : Q ≠ ⊥ := fun h0 => (hMatrixConditionIdealDistinct_2 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have hQmax : Q.IsMaximal := hQ.1.isMaximal hAevalGtElim
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => hQmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hMatrixConditionIdealDistinct_2 J hJImpl).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hMatrixConditionIdealDistinct I hI
    refine ⟨J, a, b, ha, hb, (hMatrixConditionIdealDistinct_2 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hIdealDistinct_22 I hI
    refine ⟨J, a, b, ha, hb, (hIdealDistinct_23 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩

end NormIndex

end ArtinReciprocity

end DeductionImpl
