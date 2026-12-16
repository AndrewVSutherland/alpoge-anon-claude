import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.MulIdentity

namespace ProjectiveVarieties

theorem fixedDegree : CramerGeneratesSolutionsGlobalData → MvPolynomialIsPreconnectedCondition := fun _ _ w r Δ => EqJacobsonIffNotMemAddSmulSubMemTheory.constantCoeffEqAlgebraMap Metric.isOpen_ball (convex_ball w r) Δ

end ProjectiveVarieties
