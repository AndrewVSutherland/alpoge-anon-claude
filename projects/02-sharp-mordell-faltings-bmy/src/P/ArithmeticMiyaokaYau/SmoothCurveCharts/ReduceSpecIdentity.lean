import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SpecIdentity
namespace Arithmetic.Parshin.SchemeSetting

theorem reduceSpecIdentity : IntegralPointsCondition_8 := fun evalEqPow hint =>
  reduceSpecIdentity.reduce evalEqPow hint (reduceSpecIdentity.specIdentity hint)

end Arithmetic.Parshin.SchemeSetting
