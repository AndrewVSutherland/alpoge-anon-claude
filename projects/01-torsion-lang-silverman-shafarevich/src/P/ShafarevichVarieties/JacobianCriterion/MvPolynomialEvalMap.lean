import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.DerivIdealSheafIteratePowLe

set_option autoImplicit false
namespace ProjectiveVarieties

theorem mvPolynomialEvalMap : ExpSymSubmoduleValuationSubringData → EvalIdealCondition := fun h N c k _ G κ x h0 d =>
  DifferentiableOnMetricCondition.isPrimeIffEval G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end ProjectiveVarieties
