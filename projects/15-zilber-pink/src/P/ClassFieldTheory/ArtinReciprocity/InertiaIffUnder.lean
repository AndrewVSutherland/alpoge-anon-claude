import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.GalIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.AlgEquivMemUnder
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffRamificationIdx

namespace DeductionImpl

namespace ArtinReciprocity

namespace NumberFieldFinrankCondition_12

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem inertiaIffUnder (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (intermediateFieldInProof_25 ψ))).inertia Gal(↥(intermediateFieldInProof_25 ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (intermediateFieldInProof_25 ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ intermediateFieldInProof_25 ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : intermediateFieldInProof_25 ψ) :=
        (isIntegral_algHom_iff ((intermediateFieldInProof_25 ψ).val.restrictScalars ℤ)
          (intermediateFieldInProof_25 ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have hkerImpl : ψ.ker ≤ (AlgEquiv.restrictNormalHom (intermediateFieldInProof_25 ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply injectiveInProof_48 ψ
      rw [algEquivIdentity, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (intermediateFieldInProof_25 ψ)),
        algebraMap (𝓞 (intermediateFieldInProof_25 ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (intermediateFieldInProof_25 ψ) g • x) =
          g • algebraMap (𝓞 (intermediateFieldInProof_25 ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (intermediateFieldInProof_25 ψ) (x : intermediateFieldInProof_25 ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (intermediateFieldInProof_25 ψ)) ψ.ker
      (Q.under (𝓞 (intermediateFieldInProof_25 ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) hkerImpl hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply injectiveInProof_48 ψ
    rw [algEquivIdentity, h g hg, map_one]
  · intro h g hg
    have h1 := algEquivMemUnder (intermediateFieldInProof_25 ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← algEquivIdentity, h1, map_one]

end

end NumberFieldFinrankCondition_12

end ArtinReciprocity

end DeductionImpl
