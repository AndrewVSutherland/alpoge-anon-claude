import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.GaussianGeometryMethod.DependencyMatrices.HQPowLePowLeft
import P.GaussianGeometryMethod.DependencyMatrices.FactorialBoundPowBound
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticRep
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticPre
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticFib
import P.GaussianGeometryMethod.DependencyMatrices.Transfer
import P.GaussianGeometryMethod.DependencyMatrices.TransferPoint
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticHcard
import P.GaussianGeometryMethod.DependencyMatrices.HyHN
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticTop2
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticTop
import P.GaussianGeometryMethod.DependencyMatrices.DepMatrixDep
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticHComp
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticVar
import P.GaussianGeometryEstimates.IndependenceAndRenaming.HdistLog
import P.GaussianGeometryMethod.DependencyMatrices.HxSub
import P.GaussianGeometryMethod.DependencyMatrices.LeOfSuccLeSuccDep
import P.GaussianGeometryMethod.DependencyMatrices.DepDepIdentity
import P.GaussianGeometryMethod.DependencyMatrices.DepPderivGt
import P.GaussianGeometryMethod.DependencyMatrices.DepInjective
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep7
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep8
import P.GaussianGeometryMethod.DependencyMatrices.DepHN
import P.GaussianGeometryMethod.DependencyMatrices.DepLoc
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep4
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticLattice
import P.GaussianGeometryMethod.DependencyMatrices.DepUnfold
import P.GaussianGeometryMethod.DependencyMatrices.DepOneLt
import P.GaussianGeometryMethod.DependencyMatrices.DepHComp
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep9
import P.GaussianGeometryMethod.DependencyMatrices.DepLeTrans
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep2
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep
import P.GaussianGeometryMethod.DependencyMatrices.MatrixDep
import P.GaussianGeometryMethod.DependencyMatrices.HframeDep
import P.GaussianGeometryMethod.DependencyMatrices.DepMvPolynomial
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep5
import P.GaussianGeometryMethod.DependencyMatrices.HKDep
import P.GaussianGeometryMethod.DependencyMatrices.DepVar
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep10
import P.GaussianGeometryMethod.DependencyMatrices.BoxOps
import P.GaussianGeometryMethod.DependencyMatrices.DepSubgroupEquiv
import P.GaussianGeometryEstimates.IndependenceAndRenaming.FixDep
import P.GaussianGeometryEstimates.IndependenceAndRenaming.DepMatrix
import P.GaussianGeometryMethod.DependencyMatrices.DepMatrix
import P.GaussianGeometryMethod.DependencyMatrices.DepBGt
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep3
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep6
import P.GaussianGeometryMethod.DependencyMatrices.CornerDep
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticHouse
import P.GaussianGeometryMethod.DependencyMatrices.CardLtOfLtOfLe
import P.GaussianGeometryMethod.DependencyMatrices.OneLtOnePos
import P.GaussianGeometryMethod.DependencyMatrices.SubDep
import P.GaussianGeometryMethod.DependencyMatrices.CongruenceLiouville
import P.GaussianGeometryMethod.DependencyMatrices.DepthSize
import P.GaussianGeometryMethod.DependencyMatrices.ArithmeticCondition

namespace Arithmetic.E.RuleSystemTransfer

theorem filterInProof_2 : BirationalData where
  liouvilleInProof_30 := hQPowLePowLeft
  liouvilleInProof_74 := factorialBoundPowBound
  liouvilleInProof_77 := varArithmeticRep
  liouvilleInProof_78 := varArithmeticPre
  liouvilleInProof_76 := varArithmeticFib
  arithmeticCondition := transferInProof
  liouvilleInProof_2 := transferPoint
  liouvilleInProof_44 := varArithmeticHcard
  liouvilleInProof_3 := hyHi
  liouvilleInProof_75 := varArithmeticTop
  liouvilleInProof_73 := varArithmeticTop_2
  liouvilleInProof_9 := depMatrixDep
  liouvilleInProof_13 := varArithmeticHComp
  liouvilleInProof_17 := varArithmeticVar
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
  liouvilleInProof_16 := varArithmeticLattice
  liouvilleInProof_40 := depUnfold
  liouvilleInProof_42 := depOneLt
  liouvilleInProof_36 := depHComp
  liouvilleInProof_34 := varArithmeticDep_3
  liouvilleInProof_39 := depLeTrans
  liouvilleInProof_37 := varArithmeticDep
  liouvilleInProof_72 := varArithmeticDep_10
  liouvilleInProof_25 := depZMod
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
  liouvilleInProof_43 := congruenceLiouville
  liouvilleInProof_18 := depthSize_2
  auxiliaryConstantUnfold := arithmeticCondition_120

theorem arithmeticConditionAuxiliary_2 : AtomRulesTheory.ArithmeticCondition_266 auxiliaryConstant := arithmeticConditionAuxiliary G.nonempty_binaryGaussianModel varArithmetic filterInProof_2

theorem constantMConditionAuxiliary : ConstantMCondition auxiliaryConstant := AtomRulesTheory.cardDepRuleUnfold auxiliaryConstant arithmeticConditionAuxiliary_2

end Arithmetic.E.RuleSystemTransfer
