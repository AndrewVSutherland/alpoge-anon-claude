import P.NumberFieldHouses.RestrictionOfScalars.RingHomNotMem
import P.NumberFieldHouses.RestrictionOfScalars.RingHomKerEq

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

theorem arithmeticAllDegreesForm_13 : NumberFieldPrimesCondition_2 := fun _ _ _ P =>
  ⟨fun τ => ringHomNotMem P τ, fun τ τ' h => ringHomKerEq P τ τ' h⟩

end Arithmetic.AllDegreesForm
