import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticAllDegreesForm2
import P.NumberFieldHouses.RestrictionOfScalars.LinearMapCharpolyMonic
import P.NumberFieldHouses.RestrictionOfScalars.PrimeLift
import P.NumberFieldHouses.RestrictionOfScalars.ResRed
import P.NumberFieldHouses.GaussianGeometryEstimates.MeasureBox
import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesForm
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticAllDegreesForm
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FrobBGtSubAnti
import P.GaussianGeometryMethod.LiftsAndGenerators.SchemeBranchSmoothCurveIntegralData
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticFlatCondition

namespace Arithmetic.Flat
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem boundedDegreeResRed (ring : ArithmeticAllDegreesFormCondition_7) (mvPolynomialNorm : NumberFieldDifferentIdealCondition) (frame : NumberFieldFinrankCondition_75) (basis : NormedAddCommGroupInnerProduct_5)
    (finishInProof_19 : NumberFieldIndicatorIdentity) (evalEqPow : BoundedDegreeImpl.SchemeBranchSmoothCurveIntegralData) (filterInProof_2 : BoundedDegreeImpl.BirationalData) : ArithmeticFlatCondition_2 :=
  constantTupleOver ring fun F _ _ T s m J hyp one hJImpl =>
    BoundedDegreeImpl.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempty_arithmeticGaussianGeometry_of_binaryModel)) BoundedDegreeImpl.frobBGtSubAnti GaussianGeometryEstimates.measureBox
      (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) ring mvPolynomialNorm frame basis finishInProof_19 (arithmeticAllDegreesForm_16 ModFibreTransportBotData.arithmeticAllDegreesForm_15)
      evalEqPow filterInProof_2 F T s m J hyp one (KeepKeepData.logIff.1 hJImpl)

end Arithmetic.Flat
