import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelThetaBounds.WronskianDivisibility.Filter

set_option autoImplicit false
namespace PureShimuraBounds.submoduleInProof_11.TransLeTransEqTheory

theorem vleft (polynomialEqMvPolynomial : K.SubmoduleContainsSpecialLinear_2) : MatrixDimCondition := mulEqDiagonal_2 polynomialEqMvPolynomial
theorem submoduleInProof_359 (coeffEqSign : K.SubringAddSubmonoidCondition_2) (v1 : K.Vleft) : ContainsSpecialLinearCardCondition_38 := fun _ _ _ _ _ => valuationLtOne_88 coeffEqSign v1

end PureShimuraBounds.submoduleInProof_11.TransLeTransEqTheory
