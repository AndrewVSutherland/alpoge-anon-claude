module

public import P.EffectiveFunctionFields.PrimitiveElementModels.PolynomialMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2

open Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

public theorem genToSubalgebra : CharZeroGenCondition_2 := by
  intro K _ _ ι μ w v _ hvImpl hclImpl
  have hCoeffMemL : subalgebraInProof_16 v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (hvImpl k).1)
  have hAC : subalgebraInProof_16 v ≤ (integralClosure (subalgebraInProof_16 w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (hvImpl k).2)
  let toC : subalgebraInProof_16 v →+* integralClosure (subalgebraInProof_16 w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (subalgebraInProof_16 v) (gen w) := (Subalgebra.inclusion hCoeffMemL).toAlgebra
  haveI : FaithfulSMul (subalgebraInProof_16 v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hCoeffMemL)
  haveI : IsIntegrallyClosedIn (subalgebraInProof_16 v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective hCoeffMemL, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (subalgebraInProof_16 w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (subalgebraInProof_16 w) (x : K) :=
      isIntegral_trans (A := integralClosure (subalgebraInProof_16 w) K) _ hxC
    exact ⟨⟨x, hclImpl x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (subalgebraInProof_16 v) (gen w)

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2
