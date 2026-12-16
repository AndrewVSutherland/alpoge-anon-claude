import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition2
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition
import P.ResidueGeometry.ModuleRealizations.MatrixCondition
import P.ResidueGeometry.ModuleRealizations.Subfield
import P.ResidueGeometry.ModuleRealizations.Epsilon
import P.ResidueGeometry.ModuleRealizations.YIdentity
import P.ResidueGeometry.ModuleRealizations.LamCondition
import P.ResidueGeometry.ModuleRealizations.LamHZ
import P.ResidueGeometry.ModuleRealizations.SupportIdentityHN
import P.ResidueGeometry.ModuleRealizations.TopBotLimRule

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem hcongMatrixLamHZ : PrimeNeZeroCondition_72 :=
  lamOdd_2 hyPos hcongMatrix matrixWittVector_3 huToFinset nilEventually
      limEpsilon limOutWord
    fixLineLamHa lamHZ lamCondition_2 gramNormalLimRule limRule_3 lamCondition_4 lamHZ_3
        lamFull_2 topBotLimRule
    hunitDistKeyMatrix torInProof_2

theorem arithmeticAllDegreesForm_15 : PrimeNeZeroCondition_68 := coreExpBound hcongMatrixLamHZ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
