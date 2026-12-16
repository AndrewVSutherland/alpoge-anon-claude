import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.ResidueGeometry.PrimeErrorTerms.Arithmetic
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticArithmeticFilter
import P.GaussianGeometryEstimates.ShearFamilies.Arithmetic2
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HUSupAtomDeg
import P.GaussianGeometryEstimates.IndependenceAndRenaming.IndepTop
import P.LocalDegreesAtPrimes.LipschitzStepBounds.ValuationsLemmas
import P.AbcPolynomialMethod.AtomRules.ComputableArithmeticCondition
import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition
import P.AbcPolynomialMethod.AtomRules.EqZeroOrPosAbsurd
import P.AbcPolynomialMethod.AtomRules.ZModEqZero
import P.AbcPolynomialMethod.AtomRules.AtomMemMap
import P.AbcPolynomialMethod.AtomRules.LeTransPushNeg
import P.AbcPolynomialMethod.AtomRules.HxSubmodule
import P.AbcPolynomialMethod.AtomRules.UnivDep
import P.AbcPolynomialMethod.AtomRules.HokRelativeInequalityAt
import P.AbcPolynomialMethod.AtomRules.RuleUnfold
import P.AbcPolynomialMethod.AtomRules.RulesForAllData
import P.AbcPolynomialMethod.AtomRules.SumCondition
import P.AbcPolynomialMethod.AtomRules.RuleForAllData

namespace Arithmetic.E.RuleSystemTransfer

theorem varArithmetic : VarRepInlConditionLiouvilleData where
  var := arithmeticElimInr
  leAddRightGood := arithmeticInProof_83
  rep := InlCondition.arithmeticFilter_2
  arithmeticArithmeticFilter := InlCondition.arithmeticArithmeticFilter
  fib := PminBigOperatorsTheory.offDataArithmetic
  arithmeticInProof_71 := PminBigOperatorsTheory.arithmeticInProof_71
  steps :=
    let ⟨e1, e2, i1Impl, w1Impl, mk, isHomogeneousEqSum, prodEqMul, r1, r2, _, sumMemSubmodule_2⟩ := BoundCondition.hUSupAtomDeg
    ⟨e1, e2, i1Impl, w1Impl, mk, isHomogeneousEqSum, prodEqMul, r1, r2, sumMemSubmodule_2⟩
  cardBound := UnivFilterCondition.indepTop arithmeticElimInr arithmeticInProof_83 InlCondition.arithmeticFilter_2
  exact := ValuationSubringMvPolynomial.bGt
  uniformMordellCountSharpEqRoot := AtomRulesTheory.filterInProof.rulesForAllData AtomRulesTheory.cardDep AtomRulesTheory.relativeInequalityAtDistCondition AtomRulesTheory.hokRelativeInequalityAt AtomRulesTheory.ruleUnfold
      AtomRulesTheory.filterInProof.ruleForAllData

end Arithmetic.E.RuleSystemTransfer
