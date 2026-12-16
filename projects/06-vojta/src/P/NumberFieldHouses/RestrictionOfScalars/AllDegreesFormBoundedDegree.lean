import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticAllDegreesForm2
import P.NumberFieldHouses.RestrictionOfScalars.LinearMapCharpolyMonic
import P.NumberFieldHouses.RestrictionOfScalars.PrimeLift
import P.NumberFieldHouses.RestrictionOfScalars.ResRed
import P.NumberFieldHouses.GaussianGeometryEstimates.MeasureBox
import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesForm
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticAllDegreesForm
import P.NumberFieldHouses.RestrictionOfScalars.FinrankFinrankPos
import P.NumberFieldHouses.RestrictionOfScalars.InequalityFixedDegree
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FrobBGtSubAnti
import P.NumberFieldHouses.HouseAndTraceBounds.DualValue
import P.GaussianGeometryMethod.TransferHypothesisProofs.Filter
import P.NumberFieldHouses.RestrictionOfScalars.TowerGt

namespace Arithmetic.AllDegreesForm.BoundedDegree.AddCommElimTheory
open ArithmeticProofFramework Arithmetic.BinaryForms

theorem subDep_5 : KeepKeepData.NumberFieldOrderReductionCondition := fun F _ _ T s m J hyp one hJImpl =>
  GaussianGeometryMethod.BoundedDegreeImpl.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempty_arithmeticGaussianGeometry_of_binaryModel)) GaussianGeometryMethod.BoundedDegreeImpl.frobBGtSubAnti
    GaussianGeometryEstimates.measureBox
    (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) finrankFinrankPos_4 dualValue (arithmeticAllDegreesForm_16 ModFibreTransportBotData.arithmeticAllDegreesForm_15)
    GaussianGeometryMethod.BoundedDegreeImpl.evalEqPow GaussianGeometryMethod.BoundedDegreeImpl.filterInProof_2 F T s m J hyp one (by rwa [GaussianGeometryMethod.BoundedDegreeImpl.logFinrank_9, add_comm])

theorem inequalityFixedDegree : InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have := KeepKeepData.towerInProof_6 subDep_5 t F x h₀ h₁
  rwa [KeepKeepData.existsLogCard, add_comm _ (cfInProof F)] at this

end Arithmetic.AllDegreesForm.BoundedDegree.AddCommElimTheory
