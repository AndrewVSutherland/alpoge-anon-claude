import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem aevalRename : PrimeCondition_12 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
