module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

universe u

theorem iteratedPreimageFinitePresentation : ArithmeticAbelianHeightsCondition_361.{u} := by
  intro transcendentalAlgebraMap_9 ι B _ _ _ C d _
  have : Module.Finite B (C.iteratedPreimage 0 d) := (transcendentalAlgebraMap_9 ι B C 0 d).2
  have : Module.FinitePresentation B (C.submoduleIdentity d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end Arithmetic.AbelianHeights.UniformCechExactness
