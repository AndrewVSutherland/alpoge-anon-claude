import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.MulIdentity
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.UnitsMemSubgroup
import P.ClassFieldTheory.HerbrandQuotients.FinrankEqCard
import P.ClassFieldTheory.HerbrandQuotients.FinrankIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrankIdentity_42 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    SubmoduleFieldCondition (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) ∧
      cardSubmoduleField (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card /
          Module.finrank K M := by
  classical
  have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := subgroupMemIInfLe (K := K) (M := M) S
  set σA := addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ) with hMulEqSubMem
  set addMonoidEndInProof_9 := addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ) with hPowLeMul_2
  set addMonoidEndInProof_11 := addMonoidEndInProof_7 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupInProof_41 M) (subgroupMemIInfMem S σ)
    (unitsGalRestrictMem σ) with bijOnInProof_6
  let f : Additive (subgroupInProof_41 M) →+ Additive (subgroupInProof_45 K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (subgroupInProof_45 K M S) →+
      Additive (subgroupInProof_45 K M S ⧸ (subgroupInProof_41 M).subgroupOf (subgroupInProof_45 K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = addMonoidEndInProof_9 (f a) := fun a => rfl
  have finiteIndexInProof_21 : ∀ b, g (addMonoidEndInProof_9 b) = addMonoidEndInProof_11 (g b) := fun b => rfl
  have hiterImpl : ∀ (k : ℕ) (b : Additive (subgroupInProof_45 K M S)),
      ((Additive.toMul ((⇑addMonoidEndInProof_9)^[k] b) : subgroupInProof_45 K M S) : Mˣ) =
        unitsInProof K M (σ ^ k) (Additive.toMul b : subgroupInProof_45 K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change unitsInProof K M σ ((Additive.toMul ((⇑addMonoidEndInProof_9)^[k] b) : subgroupInProof_45 K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : addMonoidEndInProof_9 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑addMonoidEndInProof_9)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [hiterImpl, hOrderOfIdentity]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (addMonoidEndInProof_9 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : addMonoidEndInProof_11 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑addMonoidEndInProof_11)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) finiteIndexInProof_21 (Module.finrank K M)) b]
    change g ((addMonoidEndInProof_9 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨argInProof_12, hALeAdd⟩ := finrankEqCard_7 σ hσ
  obtain ⟨hCf, hValueNonneg_47⟩ := finrankIdentity_53 σ hσ S hS
  obtain ⟨hBf, hQExpansionIdentity⟩ :=
    (mulIdentity_185 σA addMonoidEndInProof_9 addMonoidEndInProof_11 (Module.finrank K M) f g hf hg hfg hfσ finiteIndexInProof_21 hA hB hC).1 argInProof_12 hCf
  refine ⟨hBf, hQExpansionIdentity.trans ?_⟩
  rw [show cardSubmoduleField σA (Module.finrank K M) = _ from hALeAdd,
    show cardSubmoduleField addMonoidEndInProof_11 (Module.finrank K M) = _ from hValueNonneg_47]
  ring

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
