import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def subgroupInProof_45 (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), subgroupInProof_20 M Q 0

def subgroupInProof_41 : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range

def equivPerm_15 (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹

def unitsInProof (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)

end

noncomputable def addMonoidEndInProof_3 {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  addMonoidEndInProof_5 ((φ.comp H.subtype).codRestrict H fun x => h x x.2)

noncomputable def addMonoidEndInProof_7 {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  addMonoidEndInProof_5 (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))

def addMonoidEndInProof_4 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2

def addSubgroupInProof_24 (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker

def addMonoidEndInProof_2 {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
