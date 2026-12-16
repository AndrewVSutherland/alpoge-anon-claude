import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.FinrankIdentity2
import P.ClassFieldTheory.HerbrandQuotients.CardEqOne
import P.ClassFieldTheory.HerbrandQuotients.SubgroupLeCard

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrankBound_56 (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (subgroupInProof_39 K M S k).relIndex (subgroupInProof_31 K S) ≤
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := FieldIdentitySubmatrixCondition.finrankIdentity_42 σ hσ S hS
  have h2 := FieldIdentitySubmatrixCondition.cardEqOne_4 σ hσ S hS hK isDedekindDomainHeightOneSpectrum_8
  have h3 := FieldIdentitySubmatrixCondition.subgroupLeCard_2 σ hσ S hS k hfin.1
  unfold AddMonoidEndTheory.cardSubmoduleField at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (AddMonoidEndTheory.submoduleField (FieldIdentitySubmatrixCondition.addMonoidEndInProof_3 (FieldIdentitySubmatrixCondition.unitsInProof K M σ)
      (FieldIdentitySubmatrixCondition.subgroupInProof_45 K M S) (FieldIdentitySubmatrixCondition.subgroupMemIInfMem S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (AddMonoidEndTheory.submoduleField (FieldIdentitySubmatrixCondition.addMonoidEndInProof_3 (FieldIdentitySubmatrixCondition.unitsInProof K M σ)
      (FieldIdentitySubmatrixCondition.subgroupInProof_45 K M S) (FieldIdentitySubmatrixCondition.subgroupMemIInfMem S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end NormIndex

end ArtinReciprocity

end DeductionImpl
