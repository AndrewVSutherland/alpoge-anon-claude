import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.ProveClosedDistanceConstraints

set_option autoImplicit false
namespace ProjectiveVarieties

theorem proveClosedDistanceConstraintsMap : IdealAlgebraMapCondition → ValuationSubringIdealCondition_2 := fun _ _ K L _ _ _ O O' f I h => AbsNormPosOfNonZeroDivisorsExistsTheory.proveClosedDistanceConstraints (algebraMap K L) O O' f I h

end ProjectiveVarieties
