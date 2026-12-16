import P.ResidueGeometry.WittLinearExtensions.LamFull
import P.ResidueGeometry.WittLinearExtensions.Matrix
import P.ResidueGeometry.WittLinearExtensions.HruleOfForall
import P.ResidueGeometry.WittLinearExtensions.SubfieldFrobeniusEquiv
import P.ResidueGeometry.WittLinearExtensions.LamToNat
import P.ResidueGeometry.WittLinearExtensions.LamGam
import P.ResidueGeometry.WittLinearExtensions.LamFull3

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem lamFull_2 : LamGamCondition_2 :=
  lamFull_3 pullSubmoduleZMod hruleOfForall subfieldFrobeniusEquiv lamToNat lamGam
    lamFull

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
