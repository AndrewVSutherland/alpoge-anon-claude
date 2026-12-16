import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def subgroupInProof_34 (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def subgroupInProof_43 (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  ⨅ p ∈ S, ArtinReciprocity.NormIndex.subgroupInProof_20 K p k

def subgroupInProof_54 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k ⊔ ArtinReciprocity.NormIndex.subgroupInProof_31 K S

def CoeffCondition_14 (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S

def DeductionCondition (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p ∈ S, ¬ I ≤ p

def IdealCoeffConditionCondition (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (ρ : Ideal (𝓞 K) → Kˣ ⧸ subgroupInProof_54 K n S k) :
    Prop :=
  ∀ (I J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), I ≠ ⊥ → J ≠ ⊥ → a ≠ 0 → CoeffCondition_14 K S J →
    Ideal.span {a} * I = Ideal.span {b} * J → (u : K) * (a : K) = (b : K) →
      ρ I = (u : Kˣ ⧸ subgroupInProof_54 K n S k)

def AlgebraMapGalCondition (n : ℕ) (L : Type) [Field L] [NumberField L] [Algebra K L] (G : Set Kˣ) : Prop :=
  (∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) ∧
    ∀ σ : Gal(L/K), (∀ α : L, (∃ u ∈ G, α ^ n = algebraMap K L u) → σ α = α) → σ = 1

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
