import P.AbcPolynomialMethod.FinalStage.AevalDerivationLeRfl
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentityAevalCoeff
import P.AbcPolynomialMethod.Specialization.HstepAevalHstepHsize
import P.AbcPolynomialMethod.GrowthSteps.BGtCardMembership
import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticOne
import P.AbcPolynomialMethod.FinalStage.AbcStatementSharpInequalityAt
import P.AbcPolynomialMethod.FinalStage.RangeCoeff
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.BGtHeight
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import P.AbcPolynomialMethod.WittRootLifting.EtaleLamElim
import P.AbcPolynomialMethod.TangentProximityBounds.UnfoldMvPolynomial
import P.AbcPolynomialMethod.TangentProximityBounds.UnfoldHunit
import P.AbcPolynomialMethod.TangentProximityBounds.HdownHliftIdealSpan

namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Arithmetic Arithmetic.V NumberFieldAbc.GrowthSteps Arithmetic.V.EffectiveForm NumberFieldAbc.SystemValuationCondition

theorem unfoldPassHcalcCard (a : ℕ) : ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) :=
  bGtCardMembership arithmeticInProof_17 succIterateSuccApply hstepAevalHstepHsize unfoldPass
      hcalcCard_3
    hstepWide hstepNumBound trueGtMerge powBoundArithmetic
        addBoundSuccPos
    hstepLogBound liftHstep clearElim AbcPolynomialMethod.cardConditionArithmetic_2
        DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72
    (WittVectorMonotoneTheory.supportCoeff_9 denNumHjDep) WittCoordinateVanishing.elim
        EffectiveFormSteps.etaleLamElim a

theorem arithmeticArithmetic_4 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : NumberFieldCardCondition a (existsLogCard a i) :=
  oneGateBGt (modelInProof_12 ChartSizes.arithmeticOne_4) elimIdentity_128.monotoneOneMul
      EffectiveFormSteps.monoAevalIff arithmeticInProof_17 arithmeticSubmoduleMatrix_7
      aevalCoeff
    evalIdentityAevalCoeff (fun a => arithmeticInProof_32 (UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17) a
      JacobianCriterionHeights.TopologicalSpaceENNRealCondition.hdownHliftIdealSpan ExplicitBounds.MvPolynomialPolynomialRootClsData.unfoldMvPolynomial
          ExplicitBounds.MvPolynomialPolynomialRootClsData.unfoldHunit) unfoldPassHcalcCard hi a

theorem integerSimpleLeRfl : NumberFieldRelativeInequalityAt := MvPolynomialReflMoveIntegerCases.integerSimple.submoduleLeSum arithmeticInProof_17 expSymConstantZero
    (arithmeticArithmetic_4 le_rfl)

theorem elimInProof_3 : (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧
    AbcStatement.SharpInequalityAtTowerCondition :=
  MvPolynomialReflMoveIntegerCases.abcStatementSharpInequalityAt_2 arithmeticInProof_17 (arithmeticArithmetic_4 le_rfl) SymbolBound.rangeCoeff_2 aevalDerivationLeRfl
      SharpInequalityReduction.abcStatementLtLog

end ExplicitBounds.NumberFieldAbc.FinalStage

theorem ExplicitBounds.abcStatementSharpInequalityAll : AbcStatement.SharpInequalityAllDegrees := ExplicitBounds.NumberFieldAbc.FinalStage.elimInProof_3.2
