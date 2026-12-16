import P.PadicFrobeniusMethod.FrobeniusDeformations.UniformBounds
import P.PadicFrobeniusMethod.FrobeniusDeformations.DepGtSubring
import P.PadicFrobeniusMethod.FrobeniusDeformations.Exceptional
import P.PadicFrobeniusMethod.FrobeniusDeformations.AcMulNonsingInvCancelLeft

set_option autoImplicit false
namespace PureShimura.PadicFrobenius.AutNatTheory
open X FrobeniusMatrices
variable (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (w : SubringCountableCondition)
include ty idealIdentity fb
theorem algebraMapAlgebr : MatrixConditionMonotoneCondition → CoprimeMvPolynomialCondition := ofRealEqZero (laurentPolynomialIdealIdentity ty fb idealIdentity)
include nat w
theorem subringConditionSubmoduleCondition : RangeAlgebraMapCondition → MatrixConditionMonotoneCondition_2 → UltrafilterDerivationCondition_2 → SubringFinrankIdentityCondition → RelativeInequalityAtSubringCondition → MatMatrixCondition → BoxConditionLamCondition → MvPolynomialSubringCondition_8 → PtsCardCarrierCondition → MvPolynomialSubalgebraCondition → MvPolynomialCondition_13 → SubringCondition_10 → SubmoduleCondition_22 := depGtSubring (subfieldInProof_5 ty nat idealIdentity fb w)
variable (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : DerivationConditionMvPowerSeries)
include finrankIdentityNeZero bothIdealIdentity
theorem subringSubfieldMap_2 (cp : AddSubmonoidProjCondition) : MeasurableSpaceMeasureCondition → MvPolynomialSubringCondition_8 := depGtTwo (mulEqAdd (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) (laurentPolynomialIdealIdentity ty fb idealIdentity) finrankIdentityNeZero cp)
theorem repInr (cp : AddSubmonoidProjCondition) : SubringFinrankIdentityCondition → CoprimeExistsSingleCondition → PtsCardCarrierCondition := matrixEqExp (mulEqAdd (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) (laurentPolynomialIdealIdentity ty fb idealIdentity) finrankIdentityNeZero cp)
theorem exceptionalSubringMap (etaleLamMatrix : MatrixOverCondition_2) (ofRealEqZero : CoprimeMvPolynomialCondition) (twoPosMono : MatrixConditionMonotoneCondition) (den : MatrixConditionCondition_6) (leRflUnit : SubalgebraForAllDataCondition_3) (aut : ChevalleyGroups.SubfieldCountableCondition) : SubringFinrankIdentityCondition → CoprimeSubalgebraConditionCondition → MatrixConditionSubringCondition_2 → SubalgebraEndCondition_3 :=
  exceptionalInProof_3 (subringInProof_189 (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den) (subringInProof_181 w leRflUnit) (valuationBound_5 (subfieldInProof_5 ty nat idealIdentity fb w) aut)

end PureShimura.PadicFrobenius.AutNatTheory
