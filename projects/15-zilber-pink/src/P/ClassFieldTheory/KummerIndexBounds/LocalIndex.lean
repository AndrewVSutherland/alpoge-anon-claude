import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def subgroupInProof_20 (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def subgroupInProof_48 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def localIndexImpl (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (subgroupInProof_20 K p k ⊔ subgroupInProof_48 K M).index

def subgroupInProof_57 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)}

def subgroupInProof_31 (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), subgroupInProof_20 K q 0

def subgroupInProof_39 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  subgroupInProof_57 K M ⊓ ⨅ p ∈ S, (subgroupInProof_20 K p (k p) ⊔ subgroupInProof_48 K M)

def cardIdeal (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def IdealSpanCondition_4 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def finInf (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def valueEqZero_7 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end NormIndex

end ArtinReciprocity

end DeductionImpl
