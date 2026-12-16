import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.GalIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.IffInfinitePlaceComap

namespace DeductionImpl

namespace ArtinReciprocity

namespace NumberFieldFinrankCondition_12

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem intermediateFieldIff_5 (ψ : Gal(L/K) →* ℂˣ) (v : {v : InfinitePlace K // v.IsReal})
    (φ : L →+* ℂ) (τ : Gal(L/K)) (hφ : φ.comp (algebraMap K L) = v.1.embedding)
    (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ infinitePlaceIsReal_2 K (intermediateFieldInProof_25 ψ) ↔ ψ τ ≠ 1 := by
  set M := intermediateFieldInProof_25 ψ with hM
  set τ' : Gal(M/K) := AlgEquiv.restrictNormalHom M τ with hτ'
  set φ' : M →+* ℂ := φ.comp (algebraMap M L) with hφ'
  have h1 : φ'.comp (algebraMap K M) = v.1.embedding := by
    rw [hφ', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K M L, hφ]
  have h2 : ComplexEmbedding.IsConj φ' τ' := by
    unfold ComplexEmbedding.IsConj at hτ ⊢
    ext y
    have hy := congrArg (fun f : L →+* ℂ => f (algebraMap M L y)) hτ
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at hy ⊢
    rw [hφ']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hy, hτ']
    exact congrArg φ (AlgEquiv.restrictNormal_commutes τ M y).symm
  rw [iffInfinitePlaceComap (K := K) (M := M) v φ' τ' h1 h2]
  rw [← algEquivIdentity ψ τ, ← hτ']
  exact not_congr ((injectiveInProof_48 ψ).eq_iff' (map_one _)).symm

end

end NumberFieldFinrankCondition_12

end ArtinReciprocity

end DeductionImpl
