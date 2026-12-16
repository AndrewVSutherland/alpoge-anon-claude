import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition
import P.ResidueGeometry.ModuleRealizations.ToNatSimpAll
import P.ResidueGeometry.ModuleRealizations.MatrixFinrank
import P.ResidueGeometry.ModuleRealizations.Matrix2
import P.ResidueGeometry.ModuleRealizations.SubmoduleZMod
import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition
import P.ResidueGeometry.ModuleRealizations.LamZModCondition

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem lamCondition_4 : LamCondition_8 :=
  limStandard lamCoeff lamHunif lamHu lamHunif_2 lamElimBind
      limLevels
    lamCondition_3 comapBoundTor lamSubmoduleSubfield

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
