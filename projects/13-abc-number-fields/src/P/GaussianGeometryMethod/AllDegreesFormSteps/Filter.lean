import P.GaussianGeometryMethod.AllDegreesFormSteps.SchemeBranchSmoothCurveIntegralData
import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticCont
import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.ModuleRealizations.ContMatrix
import P.GaussianGeometryMethod.AllDegreesFormSteps.Submodule
import P.GaussianGeometryMethod.AllDegreesFormSteps.HaBGt
import P.GaussianGeometryMethod.AllDegreesFormSteps.Shift2
import P.GaussianGeometryMethod.AllDegreesFormSteps.CposEqZeroOfNotPos
import P.GaussianGeometryMethod.AllDegreesFormSteps.InlInr
import P.GaussianGeometryMethod.AllDegreesFormSteps.HousePoint2
import P.GaussianGeometryMethod.AllDegreesFormSteps.Shift
import P.GaussianGeometryMethod.AllDegreesFormSteps.NumberFieldLogHeightCondition
import P.GaussianGeometryMethod.AllDegreesFormSteps.TopBotCondition3Shift
import P.GaussianGeometryMethod.AllDegreesFormSteps.PointOrder
import P.GaussianGeometryMethod.AllDegreesFormSteps.TopBot
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticVar
import P.GaussianGeometryMethod.AllDegreesFormSteps.HousePoint
import P.GaussianGeometryMethod.AllDegreesFormSteps.SumBoundUnfold
import P.GaussianGeometryMethod.AllDegreesFormSteps.HsizeHcard
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepInt
import P.GaussianGeometryMethod.AllDegreesFormSteps.Transfer
import P.GaussianGeometryMethod.AllDegreesFormSteps.SizeCastNonneg
import P.GaussianGeometryMethod.AllDegreesFormSteps.InvOrd
import P.GaussianGeometryMethod.AllDegreesFormSteps.HcardPowBound
import P.GaussianGeometryMethod.AllDegreesFormSteps.SubmoduleCard
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepDepIdentity
import P.GaussianGeometryEstimates.IndependenceAndRenaming.DataAt
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepMatrix
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepPderivGt
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepTransfer
import P.GaussianGeometryMethod.AllDegreesFormSteps.HKDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepHComp
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticDep2
import P.GaussianGeometryMethod.AllDegreesFormSteps.DepBGt
import P.GaussianGeometryMethod.AllDegreesFormSteps.BoxOps
import P.GaussianGeometryMethod.AllDegreesFormSteps.FixDep
import P.GaussianGeometryEstimates.IndependenceAndRenaming.DepMatrix2
import P.GaussianGeometryMethod.AllDegreesFormSteps.MatrixDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticDep3
import P.GaussianGeometryMethod.AllDegreesFormSteps.CornerDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticHouse
import P.GaussianGeometryMethod.AllDegreesFormSteps.CardLtOfLtOfLe
import P.GaussianGeometryMethod.AllDegreesFormSteps.SubDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.CongruenceLiouville
import P.GaussianGeometryMethod.AllDegreesFormSteps.TransLeArithmetic
import P.GaussianGeometryMethod.AllDegreesFormSteps.DsimpPar
import P.GaussianGeometryMethod.AllDegreesFormSteps.HcardPar
import P.GaussianGeometryMethod.AllDegreesFormSteps.HcardPar2
import P.GaussianGeometryMethod.AllDegreesFormSteps.ParDivLeDivOfNonnegLeft

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

theorem evalEqPow : SchemeBranchSmoothCurveIntegralData where
  finishInProof := monoAnd
  arithmeticAllDegreesForm_7 := logNonnegMulBound
  transfer := oneBoundBoundedDegree
  finishInProof_9 := sumBound_35
  finishInProof_4 := contMatrix
  finishInProof_3 := arithmeticCont
  finishInProof_6 := arithmeticPos_3
  finishInProof_10 := isProbabilityMeasureUnfold
  finishInProof_12 := hyHR
  finishInProof_15 := hgoodHterm
  finishInProof_8 := bGtRed
  finishInProof_11 := topBot_6
  finishInProof_2 := arithmeticRep
  finishInProof_17 := locFix
  heightTransferHlocMon := subgroupEquivArithmetic
  finishInProof_7 := haBGt
  midpoint := leTransSubNonneg
  finishInProof_5 := hZMatrixCondition
  finishInProof_13 := triDistTriangle
  finishInProof_14 := hzDivLeIff
  finishInProof_16 := bGtCont

theorem filterInProof_2 : BirationalData where
  finish := repLoc
  liouvilleInProof_54 := aevalIffMono
  liouvilleInProof_50 := transferFinish
  liouvilleInProof_65 := housePoint
  liouvilleInProof_70 := cardCondition_10
  liouvilleInProof_47 := finishHlift
  liouvilleInProof_53 := basisFinrank_2
  codeEquivFin := mvPolynomialHo
  liouvilleInProof_68 := matrixMulApply_4
  swapAt := isUnitCastMul
  liouvilleInProof_58 := pointOrder
  hflatCharZero := topBot_8
  liouvilleInProof_66 := topBot_11
  liouvilleInProof_69 := houseMove_2
  liouvilleInProof_31 := lawClose
  hMap_30 := housePoint_2
  liouvilleInProof_64 := houseMove
  liouvilleInProof_51 := sumBoundUnfold
  liouvilleInProof_55 := houseBasic
  liouvilleInProof_61 := leTransSize
  liouvilleInProof_46 := valueNonnegLeTrans
  liouvilleInProof_62 := sizeCastNonneg
  liouvilleInProof_60 := sizeInProof_8
  liouvilleInProof_56 := hcardPowBound
  arithmeticCondition := transferInProof
  liouvilleInProof_2 := transferPoint
  liouvilleInProof_6 := depInt
  liouvilleInProof_26 := hzeroHrows
  liouvilleInProof_9 := depMatrixDep
  liouvilleInProof_5 := submoduleCard_6
  liouvilleInProof_3 := hyHi
  liouvilleInProof_13 := varArithmeticHComp
  liouvilleInProof_45 := hsizeHcard_2
  liouvilleInProof_29 := fibreHframe
  liouvilleInProof_17 := varArithmeticVar
  liouvilleInProof_67 := transferArithmetic
  existsMatrixDiagonal := hsizeHcard
  upperBound := hdistLog
  linearIndependentFintypeCardLe := hxSub
  liouvilleInProof := depInProof_33
  liouvilleInProof_38 := depDepIdentity_2
  liouvilleInProof_4 := depPderivGt
  liouvilleInProof_12 := depInjective
  liouvilleInProof_41 := varArithmeticDep_6
  pointRep := varArithmeticDep_2
  liouvilleInProof_14 := depHshape
  liouvilleInProof_15 := depLoc
  liouvilleInProof_11 := varArithmeticDep_4
  denDom := midpointGram
  liouvilleInProof_16 := varArithmeticLattice
  liouvilleInProof_40 := depUnfold
  liouvilleInProof_42 := depOneLt
  liouvilleInProof_36 := depHComp
  liouvilleInProof_34 := varArithmeticDep_3
  liouvilleInProof_39 := depLeTrans
  liouvilleInProof_37 := varArithmeticDep
  liouvilleInProof_32 := hframeDep
  liouvilleInProof_19 := depMvPolynomial
  liouvilleInProof_33 := varArithmeticDep_7
  liouvilleInProof_22 := hKDep
  liouvilleInProof_20 := depVar
  liouvilleInProof_35 := varArithmeticDep_9
  liouvilleInProof_8 := boxOps
  liouvilleInProof_7 := depSubgroupEquiv
  liouvilleInProof_10 := fixDep
  liouvilleInProof_21 := depMatrix_3
  corner := depMatrix_2
  liouvilleInProof_23 := depBGt
  liouvilleInProof_27 := varArithmeticDep_5
  congruence := varArithmeticDep_8
  liouville := cornerDep
  reduction := varArithmeticHouse
  liouvilleInProof_28 := cardLtOfLtOfLe
  othersInProof := oneLtOnePos
  liouvilleInProof_24 := hshapeEquivFin
  liouvilleInProof_25 := depZMod
  liouvilleInProof_43 := congruenceLiouville
  liouvilleInProof_52 := transLeArithmetic
  liouvilleInProof_18 := depthSize_2
  liouvilleInProof_30 := hQPowLePowLeft
  liouvilleInProof_57 := hcardPar
  liouvilleInProof_63 := dsimpPar
  liouvilleInProof_49 := hcountPar
  liouvilleInProof_48 := hcardPar_2
  liouvilleInProof_59 := parInProof_8

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
