import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.DerivIdealSheafIteratePowLe

set_option autoImplicit false
namespace ProjectiveVarieties

theorem charZeroCharZeroOfInjectiveAlgebra_10 : ExpSymSubmoduleValuationSubringData := fun _ _ _ _ G κ x h0 d =>
  ⟨DifferentiableOnMetricCondition.supportMemIdeal G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), DifferentiableOnMetricCondition.isIntegralEqMul x⟩

end ProjectiveVarieties
