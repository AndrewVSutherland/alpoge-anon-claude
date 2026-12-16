module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

def MatrixFderivPositivityCondition_2 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ), Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 e C → matrixFderiv

def ModelConditionArithmeticCondition : Prop := ∀ K : ℕ → ℕ, Corollaries.IntegralPointsOnCurves.MvPolynomialTotalDegreeCondition_16 K → ArithmeticCondition_12

end Arithmetic.Deduction.BinaryValues
