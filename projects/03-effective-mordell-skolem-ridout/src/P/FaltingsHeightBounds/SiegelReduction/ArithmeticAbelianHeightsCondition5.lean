module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def ArithmeticAbelianHeightsCondition_175 : Prop :=
  MatrixSiegelCondition_114 → MatrixSiegelCondition_27

def ArithmeticAbelianHeightsCondition_188 : Prop :=
  MatrixSiegelCondition_97 → MatrixSiegelCondition_15

def ArithmeticAbelianHeightsCondition_168 : Prop :=
  MatrixSiegelCondition_7 → MatrixSiegelCondition_27

end Arithmetic.AbelianHeights
