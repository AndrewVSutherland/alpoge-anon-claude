import P.BombieriLangHeights.GeneralTypeModels.RootIff2
import P.TranscendenceValuations.TrdegIntermediateFields.UniformPoints12

namespace Arithmetic.LogarithmicHeights

theorem mvPolynomialLeCard : IsCMCondition fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (IsTranscendenceBasisAtTopTheory.uniformPoints_74 : UniformPoints.IsTranscendenceBasisAtTopTheory.IsCMCondition) n k K z D a b c d μ T e f _ le_rfl

theorem general : General := (hyperbolicGtAck mvPolynomialLeCard).1

theorem special : Special := (hyperbolicGtAck mvPolynomialLeCard).2.1

theorem hyperbolic : Hyperbolic := (hyperbolicGtAck mvPolynomialLeCard).2.2

end Arithmetic.LogarithmicHeights
