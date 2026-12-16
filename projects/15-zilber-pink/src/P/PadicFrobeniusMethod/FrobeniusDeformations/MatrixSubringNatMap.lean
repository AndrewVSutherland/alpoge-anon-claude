import P.PadicFrobeniusMethod.FrobeniusDeformations.ExceptionalSubringMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop3
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop4
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop2
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialSubalgebra
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimura.PadicFrobenius.AutNatTheory
open X FrobeniusMatrices
variable (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (w : SubringCountableCondition)
include ty idealIdentity fb
theorem idealIdentityNatMap : MvPolynomialTopCondition_27 → MvPolynomialTopCondition_32 := depGtMono_2 (idealIdentityMono ty fb idealIdentity)
include nat w
theorem matrixSubringNatMap_2 : MvPolynomialTopCondition_60 → MvPolynomialTopCondition_39 → MvPolynomialTopCondition_61 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_18 → MvPolynomialTopCondition_48 → MvPolynomialTopCondition_50 → MvPolynomialTopCondition_53 → MvPolynomialTopCondition_57 → MvPolynomialTopCondition_51 → MvPolynomialTopCondition_75 → MvPolynomialTopCondition_79 → MvPolynomialTopCondition_43 := mvPolynomialTop_22 (matrixSubring ty nat idealIdentity fb w)
variable (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : MvPolynomialTopCondition_14)
include finrankIdentityNeZero bothIdealIdentity
theorem matrixSubringNatMap_7 (cp : AddSubmonoidProjCondition) : MvPolynomialTopCondition_62 → MvPolynomialTopCondition_53 := mvPolynomialTop_17 (mvPolynomialTop_15 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) (idealIdentityMono ty fb idealIdentity) finrankIdentityNeZero cp)
theorem matrixSubringNatMap (cp : AddSubmonoidProjCondition) : MvPolynomialTopCondition_11 → MvPolynomialTopCondition_78 → MvPolynomialTopCondition_57 := mvPolynomialTop_27 (mvPolynomialTop_15 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) (idealIdentityMono ty fb idealIdentity) finrankIdentityNeZero cp)
theorem matrixSubringNatMap_3 (etaleLamMatrix : MvPolynomialTopCondition_33) (ofRealEqZero : MvPolynomialTopCondition_32) (twoPosMono : MvPolynomialTopCondition_27) (den : MvPolynomialSubringCondition_6) (leRflUnit : SubalgebraMvPolynomialCondition) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) : MvPolynomialTopCondition_11 → CoprimeSubalgebraConditionCondition → MvPolynomialTopCondition_41 → MvPolynomialTopCondition_34 :=
  mvPolynomialTop_31 (mvPolynomialTop_14 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den) (mvPolynomialTop_10 w leRflUnit) (mvPolynomialTop_4 (matrixSubring ty nat idealIdentity fb w) aut)
end PureShimura.PadicFrobenius.AutNatTheory
