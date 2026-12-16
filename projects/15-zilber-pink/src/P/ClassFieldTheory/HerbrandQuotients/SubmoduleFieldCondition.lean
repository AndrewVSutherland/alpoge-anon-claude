import Mathlib

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

noncomputable section

variable {A : Type*} [AddCommGroup A]

def addMonoidEndInProof (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def submoduleField (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (addMonoidEndInProof σ n).range.addSubgroupOf (1 - σ).ker

def KerRangeCarrier (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (addMonoidEndInProof σ n).ker ⧸ (1 - σ).range.addSubgroupOf (addMonoidEndInProof σ n).ker

def cardSubmoduleField (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (submoduleField σ n) : ℚ) / Nat.card (KerRangeCarrier σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (submoduleField σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (KerRangeCarrier σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def addMonoidEndInProof_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def addMonoidEndInProof_5 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def SubmoduleFieldCondition (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (submoduleField σ n) ∧ Finite (KerRangeCarrier σ n)

end

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
