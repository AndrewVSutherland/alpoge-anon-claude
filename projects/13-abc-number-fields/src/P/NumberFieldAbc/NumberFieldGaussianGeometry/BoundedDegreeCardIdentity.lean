import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PrimeLift
import P.LocalDegreesAtPrimes.ImageDefectSums.MeasureBox
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesForm
import P.AbcPolynomialMethod.AllDegreesAbcConstants.ArithmeticAllDegreesForm
import P.LocalDegreesAtPrimes.ImageDefectBasics.FrobBGtSubAnti
import P.NumberFieldAbc.RingOfIntegersGenerators.DualValue
import P.GaussianGeometryMethod.AllDegreesFormSteps.Filter
import P.AbcPolynomialMethod.AllDegreesAbcConstants.TowerGt
import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData

namespace Arithmetic.RelativeForm
open ArithmeticProofFramework Arithmetic.AllDegreesForm

theorem boundedDegreeCardIdentity : ArithmeticRelativeFormCondition_16 :=
  fun _ _ hn hb => KeepKeepData.leSelfPowTwoNeZeroGt (fun F _ _ T s m J hyp one hJImpl =>
  GaussianGeometryMethod.BoundedDegreeImpl.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempty_arithmeticGaussianGeometry_of_binaryModel))
      GaussianGeometryMethod.BoundedDegreeImpl.frobBGtSubAnti
    GaussianGeometryEstimates.measureBox
    (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) finrankFinrankPos_4 dualValue
        (arithmeticAllDegreesForm_16 ModFibreTransportBotData.arithmeticAllDegreesForm_15)
    GaussianGeometryMethod.BoundedDegreeImpl.evalEqPow GaussianGeometryMethod.BoundedDegreeImpl.filterInProof_2 F T s m J hyp one
        (by rwa [GaussianGeometryMethod.BoundedDegreeImpl.logFinrank_9, add_comm])) hn hb

end Arithmetic.RelativeForm
