module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition

theorem arithmeticInProof_192 (bGt : CharZeroCondition_9) (remainder : IsDomainPolynomialCondition) (roots : ArithmeticVariantsCondition_35) (encoding : TotalDegreeCoeffCondition_5)
    (spanning : MvPolynomialCardCondition_38) (remainderInProof : MvPolynomialCardCondition_31) (integral : MvPolynomialCardCondition_28)
    (clause : ArithmeticVariantsCondition_52) (witness : ArithmeticVariantsCondition_38) (hWSized : MvPolynomialCardCondition_36) (valid : ArithmeticVariantsCondition_36) :
    Arithmetic.V.GrowthSteps.HeightTransferCondition_50 := fun a G G' h =>
  ⟨witness bGt encoding spanning (clause bGt (roots remainder) remainderInProof integral) a G G' h,
    valid (roots remainder) hWSized a G G' h⟩

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
