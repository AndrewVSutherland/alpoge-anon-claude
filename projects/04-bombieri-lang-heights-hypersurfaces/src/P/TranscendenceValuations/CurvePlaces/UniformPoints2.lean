import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.Hat
set_option autoImplicit false
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField GT UniformBounds
theorem uniformPoints_2 (natDegreeBound : UniformBounds.SubalgebraIsTranscendenceBasis) (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (natDegreeEqQ : UniformBounds.ValuationSubringIsTranscendence) : UniformPoints.Y.MvPolynomialAdjoinCondition_3 := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' adjoinRange_30 adjoinRange_29 le adjoinRange_28 adjoinRange_31 algebraicIndependentElim algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule p adjoinRange_29
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact generalType_3 sub totalDegreeIffEval adjoinRange_29 h0 adjoinRange_28 adjoinRange_31 algebraicIndependentElim algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd gt hY e
  · push_neg at e
    exact generalType natDegreeBound uniformBounds sub totalDegreeIffEval natDegreeEqQ adjoinRange_30 adjoinRange_29 h0 adjoinRange_28 adjoinRange_31 algebraicIndependentElim algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd gt hY e
end UniformPoints.MapEvalPushNegTheory.Y
