import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem idealEqFinrank_5 (n : ℕ) (hn : n ≠ 0) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal)
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) :
    ∏ p ∈ S, Ideal.absNorm p ^ ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p =
      n ^ Module.finrank ℚ K := by
  classical
  set N : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)} with hN
  have inlInr : N ≠ ⊥ := by
    rw [hN, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hnorm : Ideal.absNorm N = n ^ Module.finrank ℚ K := by
    rw [hN, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hprodImpl : (UniqueFactorizationMonoid.normalizedFactors N).prod = N :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors inlInr)
  have h1 : Ideal.absNorm N = ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors N).toFinset,
      Ideal.absNorm p ^ (UniqueFactorizationMonoid.normalizedFactors N).count p := by
    conv_lhs => rw [← hprodImpl]
    rw [map_multiset_prod, Finset.prod_multiset_map_count]
  rw [← hnorm, h1]
  simp only [ArtinReciprocity.NormIndex.finInf]
  symm
  apply Finset.prod_subset
  · intro p hp
    rw [Multiset.mem_toFinset] at hp
    have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp0 : p ≠ ⊥ := hpr.ne_zero
    have hmax : p.IsMaximal :=
      (Ideal.isPrime_of_prime hpr).isMaximal hp0
    apply hnS p hmax
    have hdvd : p ∣ N := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    exact Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self _)
  · intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    simp [ArtinReciprocity.NormIndex.finInf, Multiset.count_eq_zero.mpr hp]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
