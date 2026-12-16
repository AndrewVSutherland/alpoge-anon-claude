import P.PointedCurveHeights.FunctionFieldModels.PNeNatDegree
import P.PointedCurveHeights.FunctionFieldModels.Factorial
import P.PointedCurveHeights.SharpnessExamples.HeightBelow

namespace Arithmetic.MilnorWood.SharpnessExamples

theorem coreInProof_3 : DegreeMvPolynomialCondition :=
  have s := Field.filterInProof_2
  have p := s.haveIPrime s.closure
  ⟨s.closure, p, s.dimensionInProof_3 s.closure p, s.cardLeDistBound GenusImpl.NormalForms.framePre s.closure p (s.dimensionInProof_3 s.closure p),
    Field.placeDistinct, Field.LaurentSeriesOrderTheory.degreeLeGenus⟩

theorem cardEqGenus : Field.LaurentSeriesOrderTheory.SubgroupEquivBoxPminData ∧ Field.LaurentSeriesOrderTheory.SubalgebraIdealCondition_3 :=
  ⟨Field.LaurentSeriesOrderTheory.filterInProof_2.slope Field.filterInProof_2.closure, Field.LaurentSeriesOrderTheory.filterInProof_2.orderInProof_3 GenusImpl.NormalForms.framePre⟩

theorem existsEvalReflectPos (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, NumberFieldFinrankCondition_49 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (addIff_11 _ _ _ _).1 (evalReflect s g pos le)⟩

end Arithmetic.MilnorWood.SharpnessExamples
