import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace NumberFieldFinrankCondition_12

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev intermediateFieldInProof_25 (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def galIntermediateField_2 (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(intermediateFieldInProof_25 ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem algEquivIdentity (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    galIntermediateField_2 ψ (AlgEquiv.restrictNormalHom (intermediateFieldInProof_25 ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (intermediateFieldInProof_25 ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [galIntermediateField_2, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem injectiveInProof_48 (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (galIntermediateField_2 ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end NumberFieldFinrankCondition_12

end ArtinReciprocity

end DeductionImpl
