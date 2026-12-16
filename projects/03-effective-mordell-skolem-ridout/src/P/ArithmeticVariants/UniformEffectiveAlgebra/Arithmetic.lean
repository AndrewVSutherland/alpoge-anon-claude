module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.Point
public import P.ArithmeticVariants.UniformEffectiveAlgebra.CoeAevalEqEval
public import P.ArithmeticVariants.UniformEffectiveAlgebra.MvPolynomial2
public import P.ArithmeticVariants.UniformEffectiveAlgebra.Index

@[expose] public section

namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

theorem arithmeticInProof_32 : Arithmetic.V.GrowthSteps.ArithmeticCondition_21 :=
  Arithmetic.V.GrowthSteps.hliftHcover hliftHcomp coeAevalEqEval coverInverse

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
