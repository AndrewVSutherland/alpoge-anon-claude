module
public import P.AbcRelativeForms.GrowthFunctionSizes.MonotoneLeRfl
public import P.FixedDegreeWittMethod.BlowupSubstitution.UnfoldLtOrGe
public import P.FixedDegreeWittMethod.BlowupSubstitution.HZtopHtail
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Pre
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Arithmetic
public import P.FixedDegreeWittMethod.BlowupSubstitution.AevalWittVector
public import P.FixedDegreeWittMethod.BlowupSubstitution.AevalX
public import P.FixedDegreeWittMethod.BlowupSubstitution.AevalCoeff
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.SubalgebraCharP
public import P.FixedDegreeWittMethod.BlowupSubstitution.HlengthCharP
public import P.FixedDegreeWittMethod.BlowupSubstitution.OutPrime
public import P.FixedDegreeWittMethod.BlowupSubstitution.UnivCoeffIdentity
public import P.FixedDegreeWittMethod.BlowupSubstitution.InrSuccPos
public import P.FixedDegreeWittMethod.CharacteristicPElimination.CardCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix3
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeArithmetic
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeArithmetic2
public import P.FixedDegreeWittMethod.BlowupSubstitution.CoordBlowupSubst
public import P.FixedDegreeWittMethod.BlowupSubstitution.Prime
public import P.FixedDegreeWittMethod.BlowupSubstitution.RangeNatDegree
public import P.FixedDegreeWittMethod.BlowupSubstitution.FinsuppSingle
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial2

@[expose] public section

namespace Arithmetic.V.GrowthSteps

theorem arithmeticInProof_17 : MonotoneConditionCondition := monotoneLeRfl

theorem arithmeticInProof_164 : PrimeENNRealCondition := unfoldLtOrGe

theorem heightOneSpectrumValuation_7 : ComputableAddSubgroupCondition :=
  hZtopHtail
    (fun p _ => Arithmetic.WittVectorMethod.CharPAuxiliary.arithmeticSubmoduleMatrix_33 p (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_2 p)
      (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_3 p) (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_5 p))
    arithmeticInProof_164

theorem arithmeticInProof_101 : PrimeCharPCondition_29 := eqZeroOrPos_3

theorem arithmeticSubmoduleMatrix_7 : PrimeCharPCondition_24 :=
  arithmeticInProof_81
    (fun p _ K _ _ => ⟨Arithmetic.WittVectorMethod.CharPAuxiliary.coordBlowupSubst p K,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_5 p K Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_6 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_4 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree⟩)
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

end Arithmetic.V.GrowthSteps
