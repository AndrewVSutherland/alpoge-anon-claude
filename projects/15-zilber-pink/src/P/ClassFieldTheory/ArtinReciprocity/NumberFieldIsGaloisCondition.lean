import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def valuationBound_3 (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

def uniqueFactorizationMonoidInProof_2 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map fun p => (ψ (valuationBound_3 K M p) : ℂ)).prod

def IdealIsMaximalCondition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥

def infinitePlaceIsReal_2 : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex

def EmbeddingOfIsRealCondition (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)

def IdealIsCoprimeCondition (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), EmbeddingOfIsRealCondition K M m a ∧ EmbeddingOfIsRealCondition K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J

def IsCommMonObjPointConditionCondition (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}

def cardQuotInProof (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1)

def IdealIsMaximalCondition_4 (ψ : Gal(M/K) →* ℂˣ) : Prop :=
  ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m ≤ p ↔ IdealIsMaximalCondition K M p)) ∧
    ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a}) = ∏ v ∈ infinitePlaceIsReal_2 K M, modulusInProof (embedding_of_isReal v.2 (a : K))

def NumberFieldIsGaloisCondition_5 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ cardQuotInProof K M m

def NumberFieldIsGaloisCondition_10 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (m : Ideal (𝓞 K)), m ≠ ⊥ → cardQuotInProof K M m ≤ Module.finrank K M

end

end ArtinReciprocity

end DeductionImpl
