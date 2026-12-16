import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Subalgebra
import P.SiegelModularVarieties.UniformizingMaps.ValuationBound
import P.SiegelModularVarieties.UniformizingMaps.LowSubmodule
import P.SiegelModularVarieties.UniformizingMaps.MatrixMulAssoc
import P.SiegelModularVarieties.UniformizingMaps.MvPolynomial
import P.SiegelModularVarieties.UniformizingMaps.Htriv
import P.SiegelModularVarieties.UniformizingMaps.Matrix4
import P.SiegelModularVarieties.UniformizingMaps.Matrix2
import P.SiegelModularVarieties.UniformizingMaps.EntryLinearMapEntryLinearMapApply
import P.SiegelModularVarieties.UniformizingMaps.Matrix3
import P.SiegelModularVarieties.UniformizingMaps.SpanBoundHconn
import P.SiegelModularVarieties.UniformizingMaps.Matrix
import P.SiegelModularVarieties.UniformizingMaps.MeanSpanBound
import P.SiegelModularVarieties.UniformizingMaps.AddBoundSubmodule
import P.SiegelModularVarieties.UniformizingMaps.CastAddSym
import P.SiegelModularVarieties.UniformizingMaps.Shift
import P.SiegelModularVarieties.UniformizingMaps.ToCImLm
import P.SiegelModularVarieties.UniformizingMaps.SymMatrixMul
import P.SiegelModularVarieties.UniformizingMaps.ToFunCoeffMembership
import P.SiegelModularVarieties.UniformizingMaps.Hom
import P.SiegelModularVarieties.UniformizingMaps.TriIntegralBound
import P.SiegelModularVarieties.UniformizingMaps.IsOpenZeroLocus
import P.SiegelModularVarieties.UniformizingMaps.ValuationBoundCanonicalHeights
import P.SiegelModularVarieties.UniformizingMaps.SymNatAdd
import P.SiegelModularVarieties.UniformizingMaps.PairIdentityValuationBound
import P.SiegelModularVarieties.UniformizingMaps.DecayFactorial
import P.SiegelModularVarieties.UniformizingMaps.CenterInvariant
import P.SiegelModularVarieties.UniformizingMaps.Subring
import P.SiegelModularVarieties.UniformizingMaps.MemSubringIdentity
import P.SiegelModularVarieties.UniformizingMaps.LaurentPolynomial
import P.SiegelModularVarieties.UniformizingMaps.AlgebraicIndependentMatroid
import P.SiegelModularVarieties.UniformizingMaps.AnalyticAtPiIffRoot
import P.SiegelModularVarieties.UniformizingMaps.MvPolynomialEqEval
import P.SiegelModularVarieties.UniformizingMaps.PowBoundMulIdentity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mvPolynomialIffEval  : TruncCarrier where
  extInProof_42 := OptimalSubvarieties.UniformizingMaps.P.isOpenIsOpenLt
  extInProof_53 := OptimalSubvarieties.UniformizingMaps.P.memValuationBound
  extInProof_36 := OptimalSubvarieties.UniformizingMaps.P.totalDegreeEqAeval
  extInProof_45 := OptimalSubvarieties.UniformizingMaps.P.valuationBoundImage_2
  extInProof_71 := OptimalSubvarieties.UniformizingMaps.bddBelowAbsLe
  extInProof_41 := OptimalSubvarieties.UniformizingMaps.lowSubmodule
  extInProof_25 := OptimalSubvarieties.UniformizingMaps.matrixMulAssoc_4
  hHV := OptimalSubvarieties.UniformizingMaps.subringInProof_36.submoduleSym_2
  hHT := OptimalSubvarieties.UniformizingMaps.htrivKroneckerOne
  extInProof_58 := OptimalSubvarieties.UniformizingMaps.kroneckerOne
  extInProof_22 := OptimalSubvarieties.UniformizingMaps.hconnLoc
  extInProof_4 := OptimalSubvarieties.UniformizingMaps.hconnSubmodule
  extInProof_81 := OptimalSubvarieties.UniformizingMaps.repHconn
  extInProof_85 := OptimalSubvarieties.UniformizingMaps.hconnHq
  extInProof_89 := OptimalSubvarieties.UniformizingMaps.sumBoundHconn
  torsionPoints_3 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.co
  extInProof_66 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.submoduleConditionSubfieldClosure
  extInProof_87 := OptimalSubvarieties.UniformizingMaps.hconnSingleIdentity
  extInProof_16 := OptimalSubvarieties.UniformizingMaps.submoduleMatrix_101
  extInProof_64 := OptimalSubvarieties.UniformizingMaps.hconnSubring_2
  extInProof_54 := OptimalSubvarieties.UniformizingMaps.hconnAddBound
  extInProof_80 := OptimalSubvarieties.UniformizingMaps.hconnSubring
  extInProof_75 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.arithmeticOrder_2
  hD0 := OptimalSubvarieties.UniformizingMaps.meanGrpOver
  extInProof_60 := OptimalSubvarieties.UniformizingMaps.spanBoundHconn_3
  hW1Impl := OptimalSubvarieties.UniformizingMaps.meanAevalIff
  extInProof_55 := OptimalSubvarieties.UniformizingMaps.spanBoundHconn
  extInProof_51 := OptimalSubvarieties.UniformizingMaps.spanBoundHconn_2
  hW2Impl := OptimalSubvarieties.UniformizingMaps.meanSpanBound
  intCard_3 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.subfieldClosure
  extInProof_57 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.submoduleSubring_2
  extInProof_77 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.symDet
  extInProof_88 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.posDefSubmatrix
  extInProof_56 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.subringSubalgebra_4
  extInProof_93 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.triShape
  extInProof_74 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.subspaceForallMemDualAnnihilator
  extInProof_112 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.selfOfNhdsContinuous
  extInProof_65 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.submoduleMatrix_37
  extInProof_84 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.subgroupIdealIdentity
  extInProof_61 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.addBoundInl
  extInProof_69 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.submoduleLow
  extInProof_70 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.addBoundCStarAlgebra
  extInProof_78 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.addBoundSubmodule
  extInProof_72 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.triIntegralBound
  extInProof_67 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.adjoinEqTop_3
  extInProof_39 := OptimalSubvarieties.UniformizingMaps.P.pNeNatDegree
  extInProof_38 := OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst
  extInProof_40 := OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2
  extInProof_17 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.ofAddIdentity
  extInProof_24 := OptimalSubvarieties.UniformizingMaps.pairIdentityValuationBound
  extInProof_37 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.decayFactorial
  extInProof_43 := OptimalSubvarieties.UniformizingMaps.submoduleInProof_31.memSym
  extInProof_50 := OptimalSubvarieties.UniformizingMaps.P.isAlgebraicInProof_11
  extInProof_33 := OptimalSubvarieties.UniformizingMaps.valuationBoundCanonicalHeights
  extInProof_49 := OptimalSubvarieties.UniformizingMaps.spanBoundIntermediateField
  extInProof_27 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.valuationBoundGood
  extInProof_47 := OptimalSubvarieties.UniformizingMaps.P.elimIsOpen
  extInProof_76 := OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv
  extInProof_52 := OptimalSubvarieties.UniformizingMaps.P.equivFinMatrix
  symCondition := OptimalSubvarieties.UniformizingMaps.P.evalIdentity_18
  extInProof_59 := OptimalSubvarieties.UniformizingMaps.homeomorphRefl
  indepCondition_7 := OptimalSubvarieties.UniformizingMaps.Q.subringAddBound
  extInProof_15 := OptimalSubvarieties.UniformizingMaps.Q.mulIdentity_16
  extInProof_116 := OptimalSubvarieties.UniformizingMaps.algebraicIndependentMatroid_5
  extInProof_121 := OptimalSubvarieties.UniformizingMaps.subfieldClosure_6
  extInProof_105 := OptimalSubvarieties.UniformizingMaps.analyticAtPiIffRoot
  extInProof_113 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.mulIdentityExistsLinearIndepOn
  extInProof_6 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.mulIdentityHP
  extInProof_114 := OptimalSubvarieties.UniformizingMaps.Q.denseInProof_3
  extInProof_119 := OptimalSubvarieties.UniformizingMaps.Q.memSubringIdentity
  extInProof_117 := OptimalSubvarieties.UniformizingMaps.linearCombinationInl
  extInProof_115 := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.powBoundMulIdentity

theorem maxFactorial (c : SiegelModularVarieties.SequenceOfBlowupsCondition.Core) (m : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelInProof) (G : DomIntegralIdentityFinFaceData) (fl : submoduleFrame) (fkImpl : ConjData) (fb : MvPolynomialSubringCondition_2) : subalgebraInProof_13 ∧ MvPolynomialSymCondition ∧ SubmoduleSubmoduleLieCondition ∧ BinaryPolynomialIsAlgClosedCondition :=
  subalgebraInProof_142 mvPolynomialIffEval c m G fl fkImpl fb

end OptimalSubvarieties.UniformizingMaps
