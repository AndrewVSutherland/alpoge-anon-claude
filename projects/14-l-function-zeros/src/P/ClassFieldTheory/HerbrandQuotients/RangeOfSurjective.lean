import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private lemma cardIdentity_163 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma kerEqRange {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem cardIdentity_94 {G₀ G₁ G₂ G₃ computableInProof_173 cardIdentity_212 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup computableInProof_173] [AddCommGroup cardIdentity_212]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite computableInProof_173] [Finite cardIdentity_212]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ computableInProof_173) (f₄ : computableInProof_173 →+ cardIdentity_212)
    (f₅ : cardIdentity_212 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card computableInProof_173 = Nat.card G₁ * Nat.card G₃ * Nat.card cardIdentity_212 := by
  rw [cardIdentity_163 f₀, cardIdentity_163 f₁,
    cardIdentity_163 f₂, cardIdentity_163 f₃,
    cardIdentity_163 f₄, cardIdentity_163 f₅,
    kerEqRange f₅ f₀ h₅, kerEqRange f₀ f₁ h₀,
    kerEqRange f₁ f₂ h₁, kerEqRange f₂ f₃ h₂,
    kerEqRange f₃ f₄ h₃, kerEqRange f₄ f₅ h₄]
  ring

theorem rangeOfSurjective {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [kerEqRange f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [cardIdentity_163 g]
  exact mul_ne_zero h1 h2

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
