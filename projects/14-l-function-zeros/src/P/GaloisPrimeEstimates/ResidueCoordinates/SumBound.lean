module

public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity4

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem sumBound_3 {κ : Type} [Fintype κ] (A : κ → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ j, A j ω) ≤ ∑ j, eventProbability (A j) := by
  unfold eventProbability
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
