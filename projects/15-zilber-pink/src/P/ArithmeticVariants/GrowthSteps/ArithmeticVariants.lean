module
public import P.ArithmeticVariants.GrowthSteps.PlaceMulIdentity
public import P.ArithmeticVariants.GrowthSteps.HWKey
public import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicClosure
public import P.ArithmeticVariants.GrowthSteps.SumPolynomial
public import P.ArithmeticVariants.GrowthSteps.Specialise2
public import P.ArithmeticVariants.GrowthSteps.MvPolynomial3

@[expose] public section

namespace Arithmetic.V.GrowthSteps

theorem arithmeticVariants_14 : DenCondition_2 :=
  Arithmetic.Variants.Toolkit.ParameterDependence.placeMulIdentity Arithmetic.Variants.Toolkit.ParameterDependence.hWKey
    Arithmetic.Variants.Toolkit.ParameterDependence.mvPolynomialAlgebraicClosure Arithmetic.Variants.Toolkit.ParameterDependence.dualIntermediateField_2
    Arithmetic.Variants.Toolkit.ParameterDependence.mulIdentityFIdentity Arithmetic.Variants.Toolkit.ParameterDependence.matrixIntermediateField

end Arithmetic.V.GrowthSteps
