import P.BombieriLangHeights.GeneralTypeModels.RootIff
import P.TranscendenceValuations.UncountableBaseFields.RootIff

namespace Arithmetic.ProjectiveHeights

theorem birationalGtAck : BirationalImpl fun n => ack 9 (n + 1) := fun n => UniformPoints.Top.rootIff_3 n _ le_rfl

theorem general : General := (hyperbolicGtAck birationalGtAck).1.1

theorem special : Special := (hyperbolicGtAck birationalGtAck).1.2.1

theorem hyperbolic : Hyperbolic := (hyperbolicGtAck birationalGtAck).1.2.2.1

theorem rangeConditionImage : ToGrpAlgebraicCondition := (hyperbolicGtAck birationalGtAck).1.2.2.2

end Arithmetic.ProjectiveHeights
