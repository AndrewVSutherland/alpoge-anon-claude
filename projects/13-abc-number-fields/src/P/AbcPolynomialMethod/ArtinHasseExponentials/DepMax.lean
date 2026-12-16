import P.AbcPolynomialMethod.ArtinHasseExponentials.DepSubfieldGoalOf
import P.AbcPolynomialMethod.ArtinHasseExponentials.MulPosIffOfPosLeftPos2
import P.AbcPolynomialMethod.ArtinHasseExponentials.DepHZDepTransport
import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesForm2
import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticAllDegreesForm
import P.AbcPolynomialMethod.ArtinHasseExponentials.DepMax2
import P.AbcPolynomialMethod.GeneralPosition.HzeroDepDepHcont

namespace Arithmetic.AllDegreesForm.CMFieldPropertiesImpl

theorem depMax_2 :
    PrimeDepCondition_14 ∧ PrimeSubfieldCondition_20 ∧ PrimeNeZeroCondition_58 ∧ PrimeNeZeroCondition_57 ∧ ComparisonConstantDiagonalCondition ∧ ComparisonConstantDiagonalCondition_2 ∧
      ArithmeticCondition_53 :=
  ⟨DepWittVectorTheory_2.depSubfieldGoalOf, MatrixAlgCondition.mulPosIffOfPosLeftPos, depHZDepTransport, DepFactTheory_2.arithmeticAllDegreesForm_49, arithmeticAllDegreesForm_61,
    depMax_3, DepFrobeniusTheory.hzeroDepDepHcont⟩

end Arithmetic.AllDegreesForm.CMFieldPropertiesImpl
