module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_172 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), MatrixSiegelCondition_10 g M hM → MatrixSiegelCondition_14 g M hM

end Arithmetic.AbelianHeights
