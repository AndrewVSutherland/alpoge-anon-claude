import P.ResidueGeometry.WittVectorReduction.LimRule
import P.ResidueGeometry.WittVectorReduction.SuccWittVector
import P.ResidueGeometry.WittVectorReduction.LastCastSuccNeLast
import P.ResidueGeometry.WittVectorReduction.Matrix2
import P.ResidueGeometry.WittVectorReduction.HZBetaReduce
import P.ResidueGeometry.WittVectorReduction.RuleHZ

namespace Arithmetic.AllDegreesForm
open ModFibreTransportBotData ModFibreTransportBotData.FramesImpl

theorem limRule_3 : LamCondition_9 :=
  limRule_5 succWittVector absurdMatrix ruleHY hZBetaReduce ruleHZ

end Arithmetic.AllDegreesForm
