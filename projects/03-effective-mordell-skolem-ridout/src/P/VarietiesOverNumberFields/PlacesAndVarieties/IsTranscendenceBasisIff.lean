module
public import Mathlib

@[expose] public section
namespace Arithmetic.CompleteVarieties.LiftCondition_24

private theorem algebraicIndependentIff_4 {K ι : Type} [Field K] [CharZero K] (y : ι → K) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ K) y ↔ AlgebraicIndependent ℚ y :=
  algebraicIndependent_ringHom_iff_of_comp_eq (x := y)
    ((IntermediateField.botEquiv ℚ K).symm.toRingEquiv) (RingHom.id K) Function.injective_id
    (RingHom.ext_rat _ _)

theorem isTranscendenceBasisIff {K ι : Type} [Field K] [CharZero K] (x : ι → K) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependentIff_4]

end Arithmetic.CompleteVarieties.LiftCondition_24
