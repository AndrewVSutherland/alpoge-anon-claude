import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.ExistsSubmoduleFieldExact
import P.ClassFieldTheory.HerbrandQuotients.RangeOfSurjective

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private lemma mulIdentity_1068 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B) (addMonoidEndInProof_11 : AddMonoid.End C) (n : ℕ)
    (hA : SubmoduleFieldCondition σA n) (hB : SubmoduleFieldCondition addMonoidEndInProof_9 n) (hC : SubmoduleFieldCondition addMonoidEndInProof_11 n)
    (f₀ : submoduleField σA n →+ submoduleField addMonoidEndInProof_9 n) (f₁ : submoduleField addMonoidEndInProof_9 n →+ submoduleField addMonoidEndInProof_11 n) (f₂ : submoduleField addMonoidEndInProof_11 n →+ KerRangeCarrier σA n)
    (f₃ : KerRangeCarrier σA n →+ KerRangeCarrier addMonoidEndInProof_9 n) (f₄ : KerRangeCarrier addMonoidEndInProof_9 n →+ KerRangeCarrier addMonoidEndInProof_11 n) (f₅ : KerRangeCarrier addMonoidEndInProof_11 n →+ submoduleField σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    cardSubmoduleField addMonoidEndInProof_9 n = cardSubmoduleField σA n * cardSubmoduleField addMonoidEndInProof_11 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := cardIdentity_94 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (KerRangeCarrier σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (KerRangeCarrier addMonoidEndInProof_9 n) := by exact_mod_cast Nat.card_pos
  have p3Impl : (0 : ℚ) < Nat.card (KerRangeCarrier addMonoidEndInProof_11 n) := by exact_mod_cast Nat.card_pos
  have hCardIdentity_121 : (Nat.card (submoduleField σA n) : ℚ) * Nat.card (submoduleField addMonoidEndInProof_11 n) * Nat.card (KerRangeCarrier addMonoidEndInProof_9 n) =
      (Nat.card (submoduleField addMonoidEndInProof_9 n) : ℚ) * Nat.card (KerRangeCarrier σA n) * Nat.card (KerRangeCarrier addMonoidEndInProof_11 n) := by
    exact_mod_cast key
  unfold cardSubmoduleField
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 p3Impl).ne']
  linear_combination -hCardIdentity_121

theorem mulIdentity_185 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B) (addMonoidEndInProof_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = addMonoidEndInProof_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (addMonoidEndInProof_9 b) = addMonoidEndInProof_11 (g b))
    (hA : σA ^ n = 1) (hB : addMonoidEndInProof_9 ^ n = 1) (hC : addMonoidEndInProof_11 ^ n = 1) :
    (SubmoduleFieldCondition σA n → SubmoduleFieldCondition addMonoidEndInProof_11 n → SubmoduleFieldCondition addMonoidEndInProof_9 n ∧ cardSubmoduleField addMonoidEndInProof_9 n = cardSubmoduleField σA n * cardSubmoduleField addMonoidEndInProof_11 n) ∧
    (SubmoduleFieldCondition σA n → SubmoduleFieldCondition addMonoidEndInProof_9 n → SubmoduleFieldCondition addMonoidEndInProof_11 n ∧ cardSubmoduleField addMonoidEndInProof_9 n = cardSubmoduleField σA n * cardSubmoduleField addMonoidEndInProof_11 n) ∧
    (SubmoduleFieldCondition addMonoidEndInProof_9 n → SubmoduleFieldCondition addMonoidEndInProof_11 n → SubmoduleFieldCondition σA n ∧ cardSubmoduleField addMonoidEndInProof_9 n = cardSubmoduleField σA n * cardSubmoduleField addMonoidEndInProof_11 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact σA addMonoidEndInProof_9 addMonoidEndInProof_11 n f g hf hg hfg hfσ finiteIndexInProof_21 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : SubmoduleFieldCondition addMonoidEndInProof_9 n := ⟨rangeOfSurjective f₀ f₁ e₀, rangeOfSurjective f₃ f₄ e₃⟩
    exact ⟨hb, mulIdentity_1068 σA addMonoidEndInProof_9 addMonoidEndInProof_11 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : SubmoduleFieldCondition addMonoidEndInProof_11 n := ⟨rangeOfSurjective f₁ f₂ e₁, rangeOfSurjective f₄ f₅ e₄⟩
    exact ⟨hc, mulIdentity_1068 σA addMonoidEndInProof_9 addMonoidEndInProof_11 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : SubmoduleFieldCondition σA n := ⟨rangeOfSurjective f₅ f₀ e₅, rangeOfSurjective f₂ f₃ e₂⟩
    exact ⟨ha, mulIdentity_1068 σA addMonoidEndInProof_9 addMonoidEndInProof_11 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
