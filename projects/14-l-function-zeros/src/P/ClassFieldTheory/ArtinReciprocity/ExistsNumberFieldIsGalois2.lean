import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.ExistsNumberFieldIsGalois

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem existsNumberFieldIsGalois_3 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q₁ Q₂ : ℕ} (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra K M)
      (_ : IsScalarTower K L M) (_ : IsGalois K M) (ζ₁ ζ₂ : 𝓞 M), IsPrimitiveRoot ζ₁ Q₁ ∧
      IsPrimitiveRoot ζ₂ Q₂ ∧
      (∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
        g • ζ₂ = ζ₂ → g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q₁ : 𝓞 K) ∉ p → (Q₂ : 𝓞 K) ∉ p → ¬ IdealIsMaximalCondition K L p →
        ¬ IdealIsMaximalCondition K M p := by
  classical
  obtain ⟨L₁, _, _, _, _, _, hG₁, ζ, hζ, hRestrictNormalCommutes_3, hRestrictNormalCommutes_4⟩ :=
    existsNumberFieldIsGalois (K := K) (L := L) hQ₁
  obtain ⟨M, _, _, _, _, _, hG₂, ζ₂, hζ₂, hRestrictNormalCommutes_2, hRestrictNormalCommutes⟩ :=
    existsNumberFieldIsGalois (K := K) (L := L₁) hQ₂
  have : NeZero Q₁ := ⟨hQ₁.ne_zero⟩
  let algebraMapToAlgebra_11 : Algebra L M := ((algebraMap L₁ M).comp (algebraMap L L₁)).toAlgebra
  have hlocMon : ∀ x : L, algebraMap L M x = algebraMap L₁ M (algebraMap L L₁ x) := fun _ => rfl
  have argInProof_13 : IsScalarTower K L M := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [hlocMon, ← IsScalarTower.algebraMap_apply K L L₁, ← IsScalarTower.algebraMap_apply K L₁ M]
  let f : 𝓞 L₁ →+* M := (algebraMap L₁ M).comp (algebraMap (𝓞 L₁) L₁)
  have hf : Function.Injective f :=
    (algebraMap L₁ M).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L₁) L₁)
  have hμ : IsPrimitiveRoot (f ζ) Q₁ := hζ.map_of_injective hf
  refine ⟨M, inferInstance, inferInstance, algebraMapToAlgebra_11, inferInstance, argInProof_13, hG₂, hμ.toInteger, ζ₂,
    hμ.toInteger_isPrimitiveRoot, hζ₂, ?_, ?_⟩
  · intro g hGLeSize hg₁ hg₂
    have h₁ : g (f ζ) = f ζ := congrArg Subtype.val hg₁
    have hres : g.restrictNormal L₁ = 1 := by
      apply hRestrictNormalCommutes_3
      · intro x
        apply (algebraMap L₁ M).injective
        rw [AlgEquiv.restrictNormal_commutes, ← hlocMon, hGLeSize, hlocMon]
      · apply Subtype.ext
        apply (algebraMap L₁ M).injective
        change algebraMap L₁ M (g.restrictNormal L₁ (ζ : L₁)) = algebraMap L₁ M (ζ : L₁)
        rw [AlgEquiv.restrictNormal_commutes]
        exact h₁
    apply hRestrictNormalCommutes_2 g _ hg₂
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, hres]
    rfl
  · intro p hp h₁ h₂ hL
    exact hRestrictNormalCommutes p hp h₂ (hRestrictNormalCommutes_4 p hp h₁ hL)

end

end ArtinReciprocity

end DeductionImpl
