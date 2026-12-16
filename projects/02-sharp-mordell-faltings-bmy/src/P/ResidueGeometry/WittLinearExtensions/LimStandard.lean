import P.ResidueGeometry.WittLinearExtensions.LamCondition
import P.ResidueGeometry.WittLinearExtensions.LamHunif2

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem limStandard (mvPolynomialIffEval : LamSubmoduleCondition_9) (levels : ArithmeticAllDegreesFormCondition_53) (comm : LamGamCondition_3)
    (comapBound : LamSubmoduleCondition_12) (valuationBound_2 : LamSubmoduleCondition_11) (cardMembership : ArithmeticAllDegreesFormCondition_58) (standard : LamCondition_12)
    (move : PrimeNeZeroCondition_7) (lamSubmoduleSubfield : PrimeNeZeroCondition_4) : LamCondition_8 :=
  fun lim => standard (cardMembership lim mvPolynomialIffEval (levels move lamSubmoduleSubfield) (lamHunif_3 comm comapBound valuationBound_2))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
