import P.AbcRelativeForms.MinimalPolynomialModels.AbcStatementIff
import P.FixedDegreeWittMethod.BlowupSubstitution.EvalIdentityAevalCoeff
import P.AbcRelativeForms.GrowthFunctionSizes.ClearElimClear
import P.AbcRelativeForms.TaylorHenselLifting.BGtCardMembership
import P.ArithmeticVariants.ChartSizes.ArithmeticOne2
import P.AbcRelativeForms.EtaleCharts.AbcStatementSharpInequalityAt
import P.AbcRelativeForms.TaylorHenselLifting.RangeCoeff
import P.ArithmeticVariants.UniformEffectiveAlgebra.BGtHeight
import P.ArithmeticVariants.EtaleCoordinateSystems.HdownHliftIdealSpan
import P.EffectiveVojtaInequality.FunctionFieldDerivations.MvPolynomial
import P.EffectiveVojtaInequality.FunctionFieldDerivations.PolynomialMvPolynomialCondition
import P.EffectiveVojtaInequality.WittTaylorExpansion.AevalIdentity
import P.EffectiveVojtaInequality.ModelProximityRelations.SupportFinitePlace
import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

namespace Arithmetic.One
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations Arithmetic.Variants.Toolkit

theorem unfoldPassHcalcCard (a : ℕ) : ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) :=
  bGtCardMembership arithmeticInProof_17 succIterateSuccApply hstepAevalHstepHsize unfoldPass hcalcCard_3
    hstepWide hstepNumBound trueGtMerge powBoundArithmetic addBoundSuccPos
    hstepLogBound liftHstep clearElim AbcPolynomialMethod.cardConditionArithmetic_2 blockSizeInProof
    (WittTaylorExpansion.aevalIdentity_54 arithmeticSubmoduleMatrix) WittCoordinateVanishing.elim etaleLamElim FinitePlaceCoreTheory.supportFinitePlace a

theorem arithmeticArithmetic_4 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : NumberFieldCardCondition a (existsLogCard a i) :=
  oneGateBGt (modelInProof_12 ChartSizes.arithmeticOne_4) UniformlyEncardCondition.monotoneWittVector boundedDegree_2 arithmeticInProof_17 arithmeticSubmoduleMatrix_7 aevalCoeff
    evalIdentityAevalCoeff (fun a => arithmeticInProof_32 (UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17) a Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.hdownHliftIdealSpan MvPolynomialPolynomialRootClsData.unfoldMvPolynomial
      MvPolynomialPolynomialRootClsData.unfoldHunit) unfoldPassHcalcCard hi a

theorem integerSimpleLeRfl : NumberFieldRelativeInequalityAt := MvPolynomialReflMoveIntegerCases.integerSimple.submoduleLeSum arithmeticInProof_17 expSymConstantZero (arithmeticArithmetic_4 le_rfl)

theorem elimInProof_3 : (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCondition :=
  MvPolynomialReflMoveIntegerCases.abcStatementSharpInequalityAt_2 arithmeticInProof_17 (arithmeticArithmetic_4 le_rfl) SymbolBound.rangeCoeff_2 aevalDerivationLeRfl WittVectorMethod.NumberFieldSide.abcStatementLtLog

end Arithmetic.One

theorem Arithmetic.abcStatementSharpInequalityAll : AbcStatement.SharpInequalityAllDegrees := Arithmetic.One.elimInProof_3.2
