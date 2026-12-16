import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem logLogNatCastNonneg (box : LogPrimesLogCondition) (evalIdentityEvalDistinct : ConvIndexTheory.PrimesIntegralIdentityCondition_2) : PrimesIntegralIdentityCondition_4 := by
  intro A q n y z R hn hR xEqZero subringInProof_8 hy hz
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : StepLogCondition y 1 R := supportMonomialIff.2 hy
  have hz' : StepLogCondition z 1 R := supportMonomialIff.2 hz
  have col := mul_le_mul_of_nonneg_left (evalIdentityEvalDistinct A one_pos xEqZero subringInProof_8 hy' hz' q n hn) differentiableOnEqExp
  have part := (box A y z R hR xEqZero subringInProof_8 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [SubmoduleMaskElimMaskData.logInProof_2]
  nlinarith [part, col]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
