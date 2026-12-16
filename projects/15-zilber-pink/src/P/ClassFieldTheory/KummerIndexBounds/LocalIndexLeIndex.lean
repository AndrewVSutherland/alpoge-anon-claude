import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.IndexIdentity
import P.ClassFieldTheory.KummerIndexBounds.TendstoIdentity
import P.ClassFieldTheory.KummerIndexBounds.SubgroupEqCard
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem localIndexLeIndex (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) :
    (∏ p ∈ S, localIndexImpl K M p (k p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ (subgroupInProof_39 K M S k).index := by
  classical
  set H : Option (Ideal (𝓞 K)) → Subgroup Kˣ :=
    fun i => Option.elim i (subgroupInProof_57 K M) (fun p => subgroupInProof_20 K p (k p) ⊔ subgroupInProof_48 K M) with hH
  set e : Ideal (𝓞 K) ↪ Option (Ideal (𝓞 K)) := ⟨some, Option.some_injective _⟩ with he
  set s : Finset (Option (Ideal (𝓞 K))) := insert none (S.map e) with hs
  have hnone : none ∉ S.map e := by simp [he]
  have hinf : (⨅ i ∈ s, H i) = subgroupInProof_39 K M S k := by
    ext x
    simp [hs, he, hH, subgroupInProof_39, Subgroup.mem_iInf, Subgroup.mem_inf]
  have hsurj : ∀ g : Option (Ideal (𝓞 K)) → Kˣ, ∃ x : Kˣ, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i := by
    intro g
    obtain ⟨b, hb1, hb2⟩ := tendstoIdentity S hS k (fun p => g (some p)) (fun _ => g none)
    refine ⟨b, ?_⟩
    intro i hi
    rcases i with _ | p
    · show b * (g none)⁻¹ ∈ subgroupInProof_57 K M
      rw [embeddingOfIsRealIff]
      intro v _
      have hvImpl := hb2 v
      have hbx : embedding_of_isReal v.2 (b : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero b)
      have hgx : embedding_of_isReal v.2 ((g none : Kˣ) : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero _)
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_pos_iff]
      rcases lt_or_gt_of_ne hgx with hg | hg
      · right
        refine ⟨?_, hg⟩
        rcases lt_or_gt_of_ne hbx with h | h
        · exact h
        · exact absurd (hvImpl.mp h) (not_lt.mpr hg.le)
      · left
        exact ⟨hvImpl.mpr hg, hg⟩
    · have hp : p ∈ S := by simpa [hs, he] using hi
      exact Subgroup.mem_sup_left (hb1 p hp)
  have hidx := indexIdentity_3 s H hsurj
  rw [hinf, hs, Finset.prod_insert hnone, Finset.prod_map] at hidx
  rw [hidx]
  have h0 : (H none).index = 2 ^ (infinitePlaceIsReal_2 K M).card := subgroupEqCard
  rw [h0, mul_comm]
  apply le_of_eq
  congr 1

end NormIndex

end ArtinReciprocity

end DeductionImpl
