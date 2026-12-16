import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem topEqOne (ψ : Gal(M/K) →* ℂˣ) : uniqueFactorizationMonoidInProof_2 K M ψ ⊤ = 1 := by
  unfold uniqueFactorizationMonoidInProof_2
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem mulIdentity_87 (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJImpl : J ≠ ⊥) :
    uniqueFactorizationMonoidInProof_2 K M ψ (I * J) = uniqueFactorizationMonoidInProof_2 K M ψ I * uniqueFactorizationMonoidInProof_2 K M ψ J := by
  unfold uniqueFactorizationMonoidInProof_2
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using hJImpl),
    Multiset.map_add, Multiset.prod_add]

theorem valuationBoundIdentity_6 (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : uniqueFactorizationMonoidInProof_2 K M ψ p = ψ (valuationBound_3 K M p) := by
  unfold uniqueFactorizationMonoidInProof_2
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem normEqOne_28 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖uniqueFactorizationMonoidInProof_2 K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have hpowImpl : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpowImpl Nat.card_pos.ne'
  unfold uniqueFactorizationMonoidInProof_2
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end ArtinReciprocity

end DeductionImpl
