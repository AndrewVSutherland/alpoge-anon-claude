import P.AbcPolynomialMethod.Specialization.MonotoneLeRfl
import P.AbcPolynomialMethod.WittTaylorShifts.UnfoldLtOrGe
import P.AbcPolynomialMethod.WittTaylorShifts.HZtopHtail
import P.AbcPolynomialMethod.WittTaylorShifts.Pre
import P.AbcPolynomialMethod.WittTaylorShifts.Arithmetic
import P.AbcPolynomialMethod.WittTaylorShifts.AevalWittVector
import P.AbcPolynomialMethod.WittTaylorShifts.AevalX
import P.AbcPolynomialMethod.WittTaylorShifts.AevalCoeff
import P.AbcPolynomialMethod.WittTaylorShifts.ArithmeticCondition
import P.AbcPolynomialMethod.WittTaylorShifts.SubalgebraCharP
import P.AbcPolynomialMethod.WittTaylorShifts.HlengthCharP
import P.AbcPolynomialMethod.WittTaylorShifts.OutPrime
import P.AbcPolynomialMethod.WittTaylorShifts.UnivCoeffIdentity
import P.AbcPolynomialMethod.WittTaylorShifts.InrSuccPos
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentity3
import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP
import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP2
import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP3
import P.AbcPolynomialMethod.WittTaylorShifts.RangeCoeff

section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

theorem arithmeticInProof_17 : MonotoneConditionCondition := monotoneLeRfl

theorem arithmeticInProof_164 : PrimeENNRealCondition := unfoldLtOrGe

theorem heightOneSpectrumValuation_7 : ComputableAddSubgroupCondition :=
  hZtopHtail powNeZeroOut arithmeticInProof_164

theorem arithmeticInProof_101 : PrimeCharPCondition_29 := eqZeroOrPos_3

theorem arithmeticSubmoduleMatrix_7 : PrimeCharPCondition_24 :=
  arithmeticInProof_81
    (fun p _ K _ _ => ⟨evalIdentity_211 p K,
      SharpInequalityReduction.primeCharP_5 p K SharpInequalityReduction.rangeCoeff_10,
      SharpInequalityReduction.primeCharP_6 p K (SharpInequalityReduction.primeInProof_16 p) SharpInequalityReduction.rangeCoeff_10,
      SharpInequalityReduction.primeCharP_4 p K (SharpInequalityReduction.primeInProof_16 p) SharpInequalityReduction.rangeCoeff_10⟩)
    heightOneSpectrumValuation_7 arithmeticInProof_101

theorem arithmeticInProof_143 : PrimeShiftCondition := aevalWittVector

theorem aevalX_2 : PrimeCharPCondition_4 := aevalX

theorem aevalCoeff_4 : PrimeCharPCondition_58 := aevalCoeff_2 aevalX_2

theorem aevalCoeff : PrimeCharPCondition_9 := arithmeticCondition_17 aevalCoeff_4

theorem evalIdentity_25 : PrimeCharPCondition_13 := subalgebraCharP aevalX_2 arithmeticInProof_143

theorem aevalCoeff_3 : PrimeCharPCondition_61 := hlengthCharP aevalX_2 arithmeticInProof_143 aevalCoeff_4

theorem polyInProof_3 : FromBlocksDetCondition := outPrime_9

theorem aevalXArithmetic : PrimeCharPCondition_12 := univCoeffIdentity aevalX_2 arithmeticInProof_143

theorem evalIdentityAevalCoeff : PrimeCharPCondition_7 :=
  hspanCharP evalIdentity_25 aevalCoeff_3 polyInProof_3 aevalXArithmetic

end ExplicitBounds.NumberFieldAbc.GrowthSteps
