import P.AbcPolynomialMethod.PrimitiveElementConstants.BGtHeightRootFramesData
import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticVariantsCondition2
import P.NumberFieldAbc.UniformEffectiveAlgebra.MonotoneConditionCondition
import P.NumberFieldAbc.UniformEffectiveAlgebra.LangCondition
import P.NumberFieldAbc.UniformEffectiveAlgebra.IteratedPreimage
import P.NumberFieldAbc.UniformEffectiveAlgebra.Reindex
import P.NumberFieldAbc.UniformEffectiveAlgebra.Point
import P.NumberFieldAbc.UniformEffectiveAlgebra.HstepHquot

namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open Arithmetic.V.GrowthSteps

theorem bGtHeight (bGt : MonotoneConditionCondition) : BGtHeightRootFramesData where
  bGt := bGt
  height := addBoundIdLeIterateOfIdLe
  root := langCondition_3
  kernel := aevalHspan
  inverse := hstepNatDegree
  parameters := hcardBoundedDegree
  factor := langCondition_2
  generator := hstepHquot fractionRingMvPolynomial_2 charZeroCharZeroOfInjectiveAlgebra_4 aevalElim_4
  model := Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.arithmeticInProof_32

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
