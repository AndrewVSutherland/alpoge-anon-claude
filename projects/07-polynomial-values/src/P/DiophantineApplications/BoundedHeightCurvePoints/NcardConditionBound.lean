module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData

theorem ncardCondition_3 (V : ℕ → ℕ) (bound : MvPolynomialTotalDegreeCondition_16 V) (evalRingHomCompRingHom : ShiftEvalEvalCondition)
    (mapSumSumMembership : CoeffConditionShiftCondition) (shiftCondition : ShiftCondition_3) (corollariesCurves_6 : ShiftCondition_4)
    (polynomialHomEval : MvPolynomialAevalCondition_33) (mvPolynomialTotalDegreeFinsetSum : ZModTotalDegreeCondition) (isIntegralEqMul : RingKrullDimMvPolynomialCondition)
    (boundInProof_10 : EvalRingHomCondition) (boundInProof_11 : NcardConditionCondition_8) : NcardCondition_4 V :=
  boundInProof_11 V bound evalRingHomCompRingHom mapSumSumMembership shiftCondition corollariesCurves_6 polynomialHomEval mvPolynomialTotalDegreeFinsetSum isIntegralEqMul boundInProof_10

theorem ncardConditionBound_2 (V : ℕ → ℕ) (bound : MvPolynomialTotalDegreeCondition_16 V) (evalRingHomCompRingHom : ShiftEvalEvalCondition)
    (mapSumSumMembership : CoeffConditionShiftCondition) (shiftCondition : ShiftCondition_3) (corollariesCurves_6 : ShiftCondition_4)
    (polynomialHomEval : MvPolynomialAevalCondition_33) (mvPolynomialTotalDegreeFinsetSum : ZModTotalDegreeCondition) (isIntegralEqMul : RingKrullDimMvPolynomialCondition)
    (boundInProof_10 : EvalRingHomCondition) (boundInProof_11 : NcardConditionCondition_8) (pairCondition_2 : NcardConditionCondition_12) :
    CoeffConditionEvalEvalCondition_2 :=
  pairCondition_2 V (ncardCondition_3 V bound evalRingHomCompRingHom mapSumSumMembership shiftCondition corollariesCurves_6 polynomialHomEval
    mvPolynomialTotalDegreeFinsetSum isIntegralEqMul boundInProof_10 boundInProof_11)

theorem ncardCondition_4 (V : ℕ → ℕ) (bound : MvPolynomialTotalDegreeCondition_16 V) (polynomialHomEval : MvPolynomialAevalCondition_33)
    (mvPolynomialTotalDegreeFinsetSum : ZModTotalDegreeCondition) (isIntegralEqMul : RingKrullDimMvPolynomialCondition) (boundInProof_10 : EvalRingHomCondition_2)
    (boundInProof_12 : NcardConditionCondition_11) : NcardCondition_8 V :=
  boundInProof_12 V bound polynomialHomEval mvPolynomialTotalDegreeFinsetSum isIntegralEqMul boundInProof_10

theorem ncardConditionBound (V : ℕ → ℕ) (bound : MvPolynomialTotalDegreeCondition_16 V) (polynomialHomEval : MvPolynomialAevalCondition_33)
    (mvPolynomialTotalDegreeFinsetSum : ZModTotalDegreeCondition) (isIntegralEqMul : RingKrullDimMvPolynomialCondition) (boundInProof_10 : EvalRingHomCondition_2)
    (boundInProof_12 : NcardConditionCondition_11) (pairCondition_2 : NcardConditionCondition_10) : CoeffConditionEvalEvalCondition :=
  pairCondition_2 V (ncardCondition_4 V bound polynomialHomEval mvPolynomialTotalDegreeFinsetSum isIntegralEqMul boundInProof_10 boundInProof_12)

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
