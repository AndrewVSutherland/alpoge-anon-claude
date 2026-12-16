import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.CardLeLog
import P.ClassFieldTheory.ArtinReciprocity.TopNeBotIdealSubset
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainStrictBound2
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainStrictBound
import P.ClassFieldTheory.IdealLSeries.DedekindZetaEqLog
import P.ClassFieldTheory.ArtinReciprocity.DedekindZetaIdentity
import P.ClassFieldTheory.ArtinReciprocity.NormLeDedekindZeta
import P.ClassFieldTheory.ArtinReciprocity.NormLeB
import P.ClassFieldTheory.ArtinReciprocity.TendstoInvNhdsGTZeroTendstoNhdsWithinOfTendstoNhdsOfEventuallyWithin
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.SumEqCard
import P.ClassFieldTheory.ArtinReciprocity.PrimeIdealZetaSumBound
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrierEqIsCoprime
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainHeightOneSpectrum
import P.ClassFieldTheory.ArtinReciprocity.ToFunArithmeticFunction
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

private lemma sLeQuotientCarrier (hH : NumberFieldDifferentiableCondition) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (AlgebraMapCondition_5.QuotientCarrier K M m)] [Finite (AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ, Real.log ‖(AlgebraMapCondition_5.toFunArithmeticFunction hm χ).lSeriesCoeff s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(AlgebraMapCondition_5.toFunArithmeticFunction hm χ).lSeriesCoeff s‖ ≤ B := fun χ hχ =>
    AlgebraMapCondition_5.normLeB_10 hH _ (AlgebraMapCondition_5.notDFunLikeNeIff hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 hs2Impl => ?_⟩
  have hreImpl : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ, 0 < ‖(AlgebraMapCondition_5.toFunArithmeticFunction hm χ).lSeriesCoeff s‖ :=
    fun χ => norm_pos_iff.mpr (NumberFieldToFunIdealModulusData.valueNeZero_187 _ hreImpl)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ))]
  have h1 : Real.log ‖(AlgebraMapCondition_5.toFunArithmeticFunction hm (1 : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ)).lSeriesCoeff s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (AlgebraMapCondition_5.normLeDedekindZeta _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ),
      Real.log ‖(AlgebraMapCondition_5.toFunArithmeticFunction hm χ).lSeriesCoeff s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 hs2Impl).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma cardLeFinrank_8 (hH : NumberFieldDifferentiableCondition) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (AlgebraMapCondition_5.QuotientCarrier K M m)] [Finite (AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ)] :
    (Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := AlgebraMapCondition_5.dedekindZetaIdentity K
  obtain ⟨C₂, hC₂⟩ := AlgebraMapCondition_5.dedekindZetaIdentity M
  obtain ⟨C₃, hValuePos_31⟩ := AlgebraMapCondition_5.dedekindZetaEqLog M
  obtain ⟨C₄, hValueNonneg_45⟩ := AlgebraMapCondition_5.isDedekindDomainStrictBound (K := K) (M := M) hm
  obtain ⟨C₅, hOneBound_52⟩ := AlgebraMapCondition_5.isDedekindDomainStrictBound_2 M
  obtain ⟨C₆, hValueNonneg_59⟩ := sLeQuotientCarrier hH K M m hm
  set h : ℝ := (Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m) : ℝ) with hHEqSum
  set n : ℝ := (Module.finrank K M : ℝ) with denInProof_13
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine AlgebraMapCondition_5.aLeB_17 h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, hs2Impl⟩ := hs
  have hb := (hValuePos_31 s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := AlgebraMapCondition_5.primeIdealZetaSumBound_2 hcov hs1
  have hc2Impl := AlgebraMapCondition_5.primeIdealZetaSumBound {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := hValueNonneg_45 s hs1
  have hc4Impl := hOneBound_52 s hs1
  have hd := AlgebraMapCondition_5.primeIdealZetaSumBound_2 (AlgebraMapCondition_5.topNeBotIdealSubset K M m) hs1
  have he := AlgebraMapCondition_5.cardLeLog_4 (M := M) hm s hs1
  have hf := hValueNonneg_59 s hs1 hs2Impl.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have i1Impl := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have i2Impl := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have i3Impl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have i4Impl := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have powBoundInProof_12 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12]

theorem cardIdentityFiniteOrInfinite (hH : NumberFieldDifferentiableCondition) : NumberFieldIsGaloisCondition_10 := by
  intro K M _ _ _ _ _ _ m hm
  rw [← AlgebraMapCondition_5.cardIdentity_23 K M m]
  rcases finite_or_infinite (AlgebraMapCondition_5.QuotientCarrier K M m) with hfin | hinf
  · have := AlgebraMapCondition_5.isCancelMulQuotientCarrier K M m
    have : Finite (AlgebraMapCondition_5.QuotientCarrier K M m →* ℂˣ) := AlgebraMapCondition_5.dualNumberPerm
    exact_mod_cast cardLeFinrank_8 hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end ArtinReciprocity

end DeductionImpl
