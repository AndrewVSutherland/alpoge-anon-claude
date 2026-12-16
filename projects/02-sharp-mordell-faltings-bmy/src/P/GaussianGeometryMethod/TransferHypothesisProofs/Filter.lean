import P.GaussianGeometryMethod.LiftsAndGenerators.SchemeBranchSmoothCurveIntegralData
import P.GaussianGeometryMethod.TransferHypothesisProofs.MonoAnd
import P.GaussianGeometryMethod.TransferHypothesisProofs.LogNonnegMulBound
import P.GaussianGeometryMethod.TransferHypothesisProofs.OneBoundBoundedDegree
import P.GaussianGeometryMethod.TransferHypothesisProofs.SumBound
import P.GaussianGeometryMethod.TransferHypothesisProofs.ContMatrix
import P.GaussianGeometryMethod.TransferHypothesisProofs.ArithmeticCont
import P.GaussianGeometryMethod.TransferHypothesisProofs.Submodule
import P.GaussianGeometryMethod.TransferHypothesisProofs.IsProbabilityMeasureUnfold
import P.GaussianGeometryMethod.TransferHypothesisProofs.MetricAbsLe
import P.GaussianGeometryMethod.TransferHypothesisProofs.HgoodHterm
import P.GaussianGeometryMethod.TransferHypothesisProofs.BGtRed
import P.ResidueGeometry.FibreBounds.TopBot4
import P.GaussianGeometryMethod.TransferHypothesisProofs.ArithmeticRep
import P.GaussianGeometryMethod.TransferHypothesisProofs.LeTransSubNonneg
import P.GaussianGeometryMethod.TransferHypothesisProofs.HZMatrixCondition
import P.GaussianGeometryMethod.TransferHypothesisProofs.TriDistTriangle
import P.GaussianGeometryMethod.TransferHypothesisProofs.HzDivLeIff
import P.GaussianGeometryMethod.TransferHypothesisProofs.BGtCont
import P.GaussianGeometryMethod.DependencyLiftSteps.RepLoc
import P.GaussianGeometryMethod.DependencyLiftSteps.LiftOff
import P.GaussianGeometryMethod.DependencyLiftSteps.TransferFinish
import P.GaussianGeometryMethod.TransferHypothesisProofs.HousePoint
import P.GaussianGeometryMethod.DependencyLiftSteps.Shift
import P.GaussianGeometryMethod.DependencyLiftSteps.InlInr
import P.GaussianGeometryMethod.TransferHypothesisProofs.BasisFinrank
import P.GaussianGeometryMethod.TransferHypothesisProofs.MvPolynomialHo
import P.GaussianGeometryMethod.TransferHypothesisProofs.MatrixMulApply
import P.GaussianGeometryMethod.TransferHypothesisProofs.IsUnitCastMul
import P.GaussianGeometryMethod.TransferHypothesisProofs.PointOrder
import P.GaussianGeometryMethod.TransferHypothesisProofs.TopBotCondition3Shift
import P.GaussianGeometryMethod.TransferHypothesisProofs.TopBot
import P.GaussianGeometryEstimates.Ultralimits.HouseMove
import P.GaussianGeometryMethod.TransferHypothesisProofs.LawClose
import P.GaussianGeometryMethod.DependencyLiftSteps.HousePoint
import P.GaussianGeometryMethod.TransferHypothesisProofs.HouseMove
import P.GaussianGeometryMethod.TransferHypothesisProofs.SumBoundUnfold
import P.GaussianGeometryMethod.TransferHypothesisProofs.HouseBasic
import P.GaussianGeometryMethod.TransferHypothesisProofs.LeTransSize
import P.GaussianGeometryMethod.TransferHypothesisProofs.ValueNonnegLeTrans
import P.GaussianGeometryMethod.TransferHypothesisProofs.SizeCastNonneg
import P.GaussianGeometryMethod.TransferHypothesisProofs.InvOrd
import P.GaussianGeometryMethod.TransferHypothesisProofs.HcardPowBound
import P.GaussianGeometryMethod.TransferHypothesisProofs.InvOrd2
import P.GaussianGeometryMethod.LiftsAndGenerators.MemInterDependsOn
import P.GaussianGeometryMethod.LiftsAndGenerators.ExchangeInd
import P.GaussianGeometryMethod.LiftsAndGenerators.SubmoduleSizeMono
import P.GaussianGeometryMethod.LiftsAndGenerators.KeepHa
import P.GaussianGeometryMethod.DependencyLiftSteps.Transfer
import P.GaussianGeometryMethod.TransferHypothesisProofs.TransferPoint
import P.GaussianGeometryMethod.DependencyLiftSteps.DepInt
import P.GaussianGeometryMethod.TransferHypothesisProofs.HzeroHrows
import P.GaussianGeometryMethod.DependencyLiftSteps.DepMatrixDep
import P.GaussianGeometryMethod.DependencyLiftSteps.SubmoduleCard
import P.GaussianGeometryMethod.DependencyLiftSteps.LowerHy
import P.GaussianGeometryMethod.TransferHypothesisProofs.VarArithmeticHComp
import P.GaussianGeometryMethod.DependencyLiftSteps.HsizeHcard
import P.GaussianGeometryMethod.DependencyLiftSteps.FibreHframe
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticVar
import P.GaussianGeometryMethod.DependencyLiftSteps.TransferArithmetic
import P.GaussianGeometryMethod.DependencyLiftSteps.DataAt
import P.GaussianGeometryEstimates.IndependenceAndRenaming.HdistLog2
import P.GaussianGeometryMethod.DependencyLiftSteps.HxSub
import P.GaussianGeometryMethod.DependencyLiftSteps.LeOfSuccLeSuccDep
import P.GaussianGeometryMethod.DependencyLiftSteps.DepDepIdentity
import P.GaussianGeometryMethod.DependencyLiftSteps.DepPderivGt
import P.GaussianGeometryMethod.DependencyLiftSteps.DepInjective
import P.GaussianGeometryMethod.RandomIntegerVariables.VarArithmeticDep
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep4
import P.GaussianGeometryMethod.DependencyLiftSteps.DepHN
import P.GaussianGeometryMethod.DependencyLiftSteps.DepLoc
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep2
import P.GaussianGeometryMethod.TransferHypothesisProofs.MidpointGram
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticLattice
import P.GaussianGeometryMethod.DependencyLiftSteps.DepUnfold
import P.GaussianGeometryMethod.DependencyLiftSteps.DepOneLt
import P.GaussianGeometryMethod.DependencyLiftSteps.DepHComp
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep5
import P.GaussianGeometryMethod.DependencyLiftSteps.DepLeTrans
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep
import P.GaussianGeometryMethod.DependencyLiftSteps.HframeDep
import P.GaussianGeometryMethod.TransferHypothesisProofs.DepMvPolynomial
import P.GaussianGeometryMethod.TransferHypothesisProofs.VarArithmeticDep
import P.GaussianGeometryMethod.DependencyLiftSteps.HKDep
import P.GaussianGeometryMethod.DependencyLiftSteps.DepVar
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep7
import P.GaussianGeometryMethod.AllDegreesFormSteps.BoxOps
import P.GaussianGeometryMethod.TransferHypothesisProofs.DepSubgroupEquiv
import P.GaussianGeometryMethod.AllDegreesFormSteps.FixDep
import P.GaussianGeometryEstimates.IndependenceAndRenaming.DepMatrix2
import P.GaussianGeometryMethod.DependencyLiftSteps.DepMatrix
import P.GaussianGeometryMethod.DependencyLiftSteps.DepBGt
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep6
import P.GaussianGeometryMethod.DependencyLiftSteps.VarArithmeticDep3
import P.GaussianGeometryMethod.AllDegreesFormSteps.CornerDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmeticHouse
import P.GaussianGeometryMethod.AllDegreesFormSteps.CardLtOfLtOfLe
import P.GaussianGeometryMethod.DependencyLiftSteps.OneLtOnePos
import P.GaussianGeometryMethod.AllDegreesFormSteps.SubDep
import P.GaussianGeometryMethod.DependencyLiftSteps.MatrixDep
import P.GaussianGeometryMethod.AllDegreesFormSteps.CongruenceLiouville
import P.GaussianGeometryMethod.TransferHypothesisProofs.TransLeArithmetic
import P.GaussianGeometryMethod.TransferHypothesisProofs.DepthSize
import P.GaussianGeometryMethod.TransferHypothesisProofs.HQPowLePowLeft
import P.GaussianGeometryMethod.TransferHypothesisProofs.HcardPar2
import P.GaussianGeometryMethod.TransferHypothesisProofs.DsimpPar
import P.GaussianGeometryMethod.TransferHypothesisProofs.HcountPar
import P.GaussianGeometryMethod.TransferHypothesisProofs.HcardPar
import P.GaussianGeometryMethod.TransferHypothesisProofs.ParDivLeDivOfNonnegLeft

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
  liouvilleInProof_79 := sizeInProof_13
  liouvilleInProof_56 := hcardPowBound
  depInd := depInd
  existsDisjointRenaming := existsDisjointRenaming
  liouvilleInProof_81 := levelFree
  liouvilleInProof_82 := exchangeInd
  liouvilleInProof_80 := submoduleSizeMono
  liouvilleInProof_83 := keepHa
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
