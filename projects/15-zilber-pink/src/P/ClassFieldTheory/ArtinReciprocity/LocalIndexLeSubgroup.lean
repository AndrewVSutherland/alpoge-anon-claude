import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.LocalIndexLeIndex
import P.ClassFieldTheory.ArtinReciprocity.SubgroupBound

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem localIndexLeSubgroup (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p)
    (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ valueEqZero_7 K m, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤
      cardQuotInProof K M m *
        (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m)).relIndex (subgroupInProof_31 K (T ∪ valueEqZero_7 K m)) := by
  classical
  set S := T ∪ valueEqZero_7 K m with hSdef
  set W := subgroupInProof_39 K M S (finInf K m) with hW
  set E := subgroupInProof_31 K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := localIndexLeIndex (M := M) S hS (finInf K m)
  have h2 := subgroupBound_4 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * cardQuotInProof K M m := Nat.mul_le_mul_left _ h2
    _ = cardQuotInProof K M m * W.relIndex E := Nat.mul_comm _ _

end NormIndex

end ArtinReciprocity

end DeductionImpl
