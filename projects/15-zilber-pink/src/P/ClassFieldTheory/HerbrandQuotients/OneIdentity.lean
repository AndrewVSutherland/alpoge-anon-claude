import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.RangeLeKer

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private theorem cardIdentity_204 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem cardIdentity_172 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem cardIdentity_192 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (submoduleField σ n) = Nat.card (KerRangeCarrier σ n) := by
  have h1 := cardIdentity_204 (1 - σ).ker (addMonoidEndInProof σ n).range (rangeLeKer σ n hσ)
  have h2 := cardIdentity_204 (addMonoidEndInProof σ n).ker (1 - σ).range (rangeLeKer_2 σ n hσ)
  have h3 := cardIdentity_172 (1 - σ)
  have h4 := cardIdentity_172 (addMonoidEndInProof σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (addMonoidEndInProof σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (addMonoidEndInProof σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((addMonoidEndInProof σ n).ker ⧸ (1 - σ).range.addSubgroupOf (addMonoidEndInProof σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (addMonoidEndInProof σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (addMonoidEndInProof σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((addMonoidEndInProof σ n).ker ⧸ (1 - σ).range.addSubgroupOf (addMonoidEndInProof σ n).ker) *
      (Nat.card (addMonoidEndInProof σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem oneIdentity_73 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    SubmoduleFieldCondition σ n ∧ cardSubmoduleField σ n = 1 := by
  have pairIdentity : Finite (submoduleField σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (addMonoidEndInProof σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (KerRangeCarrier σ n) :=
    inferInstanceAs (Finite ((addMonoidEndInProof σ n).ker ⧸ (1 - σ).range.addSubgroupOf (addMonoidEndInProof σ n).ker))
  refine ⟨⟨pairIdentity, f1⟩, ?_⟩
  have p : 0 < Nat.card (submoduleField σ n) :=
    haveI : Nonempty (submoduleField σ n) := ⟨0⟩
    Nat.card_pos
  unfold cardSubmoduleField
  rw [← cardIdentity_192 σ n hσ]
  have : (Nat.card (submoduleField σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
