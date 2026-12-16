import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

theorem mulIdentity_1437 (σ : AddMonoid.End A) (n : ℕ) : addMonoidEndInProof σ n * σ = σ * addMonoidEndInProof σ n := by
  unfold addMonoidEndInProof
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem mulEqPow_61 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * addMonoidEndInProof σ n = 1 - σ ^ n := by
  unfold addMonoidEndInProof
  exact mul_neg_geom_sum σ n

theorem rangeLeKer (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (addMonoidEndInProof σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * addMonoidEndInProof σ n) a = 0
  rw [mulEqPow_61, hσ, sub_self]
  rfl

theorem rangeLeKer_2 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (addMonoidEndInProof σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (addMonoidEndInProof σ n * (1 - σ)) a = 0
  have h : addMonoidEndInProof σ n * (1 - σ) = (1 - σ) * addMonoidEndInProof σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mulIdentity_1437]
  rw [h, mulEqPow_61, hσ, sub_self]
  rfl

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
