import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceNormBound
import P.ClassFieldTheory.KummerIndexBounds.PMemPowerSeries
import P.ClassFieldTheory.KummerIndexBounds.SubgroupBound
import P.ClassFieldTheory.KummerIndexBounds.IndexDistinct
import P.ClassFieldTheory.KummerIndexBounds.IndexBound
import P.ClassFieldTheory.KummerIndexBounds.IdealEqFinrank
import P.ClassFieldTheory.KummerIndexBounds.IndexIdentity2
import P.ClassFieldTheory.KummerIndexBounds.ToAddMultiplicative
import P.ClassFieldTheory.KummerIndexBounds.IsComplex
import P.ClassFieldTheory.KummerIndexBounds.ExistsNumberFieldIsGalois
import P.ClassFieldTheory.KummerIndexBounds.GalEqOne
import P.ClassFieldTheory.KummerIndexBounds.NotSubgroupEqBotIffForall
import P.ClassFieldTheory.KummerIndexBounds.CardLeFinrank
import P.ClassFieldTheory.KummerIndexBounds.ExistsSubgroupZMod
import P.ClassFieldTheory.KummerIndexBounds.IdealEqRingHom
import P.ClassFieldTheory.KummerIndexBounds.MonoidHomIdealEq
import P.ClassFieldTheory.KummerIndexBounds.Surjective
import P.ClassFieldTheory.KummerIndexBounds.IndexNeZero
import P.ClassFieldTheory.KummerIndexBounds.ToFunEqOne
import P.ClassFieldTheory.KummerIndexBounds.CardEqSubgroupOf

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem qNeBot (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prodIff_7 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prodNeBot (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact qNeBot p (hS p hp)

private theorem indexLeCard {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index
      ≤ ∏ p ∈ S, (subgroupInProof_34 K n ⊔ ArtinReciprocity.NormIndex.subgroupInProof_20 K p k).index := indexBound_4 n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (indexDistinct_5 hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, idealEqFinrank_5 n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem toFunEqValuationBound_3 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : NumberFieldToFunIdealModulusData K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (powerSeries : Finset (Ideal (𝓞 K)))
    (hT0Impl : ∀ q ∈ powerSeries, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ powerSeries, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ ArtinReciprocity.IdealIsMaximalCondition K L p ∧ c.toFun p = ψ (ArtinReciprocity.valuationBound_3 K L p) := by
  classical
  have hn0Impl : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := isComplexInProof_2 hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, hExistsMaxImageCard, hValuationIdentity_2, hSn, hSumNonnegIdentity_10, hclImpl⟩ := pMemPowerSeries c.modulus c.hModulusNeBot n (by omega) powerSeries
    (fun q hq => ⟨(hT0Impl q hq).2.1, (hT0Impl q hq).2.2⟩)
  obtain ⟨k₁, blockSizeInProof_14⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S) =
      (subgroupInProof_34 K n).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S) := by
    intro k hk
    have hC := subgroupBound_3 hn hζ S hExistsMaxImageCard hclImpl hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have hAlgebraMapDistinct : ∀ k, k₁ ≤ k → (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index ≠ 0 := fun k hk =>
    indexNeZero_2 hn0Impl hζ S hExistsMaxImageCard k (fun p hp => by have := hk₁ k hk p hp; omega)
  have realInProof_55 : ∀ k, k₁ ≤ k →
      (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    indexLeCard hn0Impl hζ S hExistsMaxImageCard hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (subgroupInProof_54 K n S k).index *
      ((subgroupInProof_34 K n).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S)).index =
        (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact indexIdentity_10 _ _
  have hfin : ((subgroupInProof_34 K n).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact hAlgebraMapDistinct k₁ le_rfl h.symm
  obtain ⟨F, hEncardEqIndex, hFUImpl, hHFirr⟩ := uEqV_8 hn hζ S hExistsMaxImageCard
  have hlowImpl : n ^ (S.card + nrComplexPlaces K) ≤
      ((subgroupInProof_34 K n).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S)).index :=
    hEncardEqIndex.trans (cardLeSubgroupOf _ _ hfin F hFUImpl hHFirr)
  obtain ⟨G₀, hNrComplexPlaces_2, hNrComplexPlaces_3⟩ :=
    cardEqSubgroupOf (subgroupInProof_34 K n) (ArtinReciprocity.NormIndex.subgroupInProof_31 K S) hfin
  obtain ⟨L, fL, idealInProof_5, hIdeal_11, hIdeal_9, hIdeal_8⟩ := existsNumberFieldIsGalois_2 hn0Impl hζ G₀
  obtain ⟨hab, hpowImpl⟩ := galEqOne hn0Impl hζ hIdeal_8
  have hIsUnramifiedInEqBy : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ ArtinReciprocity.IdealIsMaximalCondition K L p := by
    intro p hp hpS
    refine notSubgroupEqBotIffForall hn0Impl hζ hIdeal_8 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := hNrComplexPlaces_2 u hu
    simp only [ArtinReciprocity.NormIndex.subgroupInProof_31, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have hdegImpl : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine hlowImpl.trans ?_
    rw [← hNrComplexPlaces_3]
    exact cardLeFinrank_8 hn0Impl hζ hIdeal_8
  have hGalIdeal : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact hIsUnramifiedInEqBy p hp hpS (neBotOfIsMaximalOfNotIsFieldRingOf hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, ArtinReciprocity.NormIndex.finInf K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ IicPrimeCardCondition.submonoidDep K L, ArtinReciprocity.NormIndex.finInf K (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus p :=
    ⟨_, rfl⟩
  have hNrComplexPlaces : k₁ ≤ k := by omega
  have realInProof_40 : ∀ p ∈ S, ArtinReciprocity.NormIndex.finInf K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => ArtinReciprocity.NormIndex.finInf K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hGal : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      ArtinReciprocity.NormIndex.finInf K (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ IicPrimeCardCondition.submonoidDep K L := by simp [IicPrimeCardCondition.submonoidDep]
    have h1 := Finset.single_le_sum
      (f := fun χ => ArtinReciprocity.NormIndex.finInf K (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ IicPrimeCardCondition.submonoidDep K L,
      ArtinReciprocity.NormIndex.finInf K (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := existsSubgroupZMod_2 n S k hExistsMaxImageCard hclImpl
  have hQne : (subgroupInProof_54 K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k hNrComplexPlaces
    rw [h0, zero_mul] at h
    exact hAlgebraMapDistinct k hNrComplexPlaces h.symm
  have hleInProof : (subgroupInProof_54 K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k hNrComplexPlaces
    have h2 := realInProof_55 k hNrComplexPlaces
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos hn0Impl _
    have h3 : (subgroupInProof_54 K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (subgroupInProof_54 K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (subgroupInProof_54 K n S k).index * ((subgroupInProof_34 K n).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_31 K S)).index :=
            Nat.mul_le_mul_left _ hlowImpl
        _ = (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ subgroupInProof_54 K n S k) := Nat.finite_of_card_ne_zero hQne
  have hCardEqBy_21 : Nat.card (Kˣ ⧸ subgroupInProof_54 K n S k) ≤ Nat.card Gal(L/K) := hleInProof.trans hdegImpl
  obtain ⟨realInProof_69, hPolynomialEqZero_3⟩ := idealEqRingHom_2 n S k hExistsMaxImageCard hclImpl c (hemp _) hValuationIdentity_2 realInProof_40 hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ subgroupInProof_54 K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ subgroupInProof_54 K n S k, IdealCoeffConditionCondition K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        DeductionCondition K S I → (θ (ρ' I) : ℂ) = (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun I :=
    fun χ => idealEqRingHom_2 n S k hExistsMaxImageCard hclImpl _ (hemp _) (hGalIdeal χ) (hGal χ)
      (fun I hI hcop => toFunEqOne_2 hpowImpl χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ DeductionCondition K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prodIff_7 S hExistsMaxImageCard p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, qNeBot p hp⟩
    rwa [hp.eq_of_le (hExistsMaxImageCard q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine monoidHomIdealEq hab χ χ' (∏ q ∈ S, q) (prodNeBot S hExistsMaxImageCard) ?_
    intro p hp hpa isDedekindDomainHeightOneSpectrum_8
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← toFunEqValuationBound hab χ p hp isDedekindDomainHeightOneSpectrum_8,
      ← toFunEqValuationBound hab χ' p hp isDedekindDomainHeightOneSpectrum_8, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := surjectiveInProof_19 hab Θ hinj hCardEqBy_21 realInProof_69
  refine ⟨L, fL, idealInProof_5, hIdeal_11, hIdeal_9, hab, ψ, ∏ q ∈ S, q, prodNeBot S hExistsMaxImageCard, ?_, ?_⟩
  · intro q hq hle
    exact hSumNonnegIdentity_10 q hq ((prodIff_7 S hExistsMaxImageCard q (hT0Impl q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have isDedekindDomainHeightOneSpectrum_8 := hIsUnramifiedInEqBy p hp hnS
    refine ⟨isDedekindDomainHeightOneSpectrum_8, ?_⟩
    rw [← hPolynomialEqZero_3 ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      toFunEqValuationBound hab ψ p hp isDedekindDomainHeightOneSpectrum_8]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
