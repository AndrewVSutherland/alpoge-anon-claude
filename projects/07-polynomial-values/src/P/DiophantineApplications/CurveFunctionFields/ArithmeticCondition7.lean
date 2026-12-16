module
public import P.DiophantineApplications.CurveFunctionFields.Smooth2
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition4

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
open Arithmetic.CurveFunctionFields

def ArithmeticCondition_22 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∀ n, EtaleCoordinatesFrameCurParData n → NormedAddCommGroupInnerProduct_3 n

def ArithmeticCondition_632 : Prop := ∀ n, EtaleCoordinatesFrameCurParData n → ErrMonotoneCondition n

end Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
