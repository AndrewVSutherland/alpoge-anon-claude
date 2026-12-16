import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.ZeroOfEvalZeroEvalEqProdRoots
import P.TranscendenceValuations.BoundedComplexityLifts.IWithUnfoldingAll
import P.TranscendenceValuations.BoundedComplexityLifts.RatFuncAdjoinX
import P.TranscendenceValuations.BoundedComplexityLifts.Cases
set_option autoImplicit false
open FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm
open MvPolynomial (aeval)
open EffectiveElimination.B.Z (boundedDegree_10 mvPolynomialBound_3 boundedDegreeMvPolynomial_6 b0Impl b1Impl boundedDegree_17 boundedDegree_11 evalInProof_2 exceptionalInProof_2)
open EquationIffNonsingularOfEventuallyTheory.EquationIffNonsingularOfEventuallyTheory_2 (HasDerivAtCondition)
open scoped Classical
noncomputable section

namespace GrpLeadingCoeffNeZeroTheory.ZeroOfEvalZeroRootsMapTheory
attribute [local irreducible] EffectiveElimination.T
section
end

section
end

section
section
end
end
theorem dNotMemAdjoin {g : ℕ} {a : AlgebraicNumbersImpl} : matrixInProof_2 g a ↔ TotalDegreeCondition (Empty.elim : Empty → AlgebraicNumbersImpl) g a :=
  ⟨fun h => ⟨Nat.zero_le _, evalInProof_2 (f := fun _ : Unit => none) (fun _ _ _ => rfl) h le_rfl⟩, fun h => evalInProof_2 (f := fun _ : Option Empty => ())
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl) ((congrArg (Exceptional g) (funext (by rintro (_ | ⟨⟨⟩⟩); rfl))).mp h.2) le_rfl⟩

section
end

end GrpLeadingCoeffNeZeroTheory.ZeroOfEvalZeroRootsMapTheory
