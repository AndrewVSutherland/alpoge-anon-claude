import P.SzpiroConjecture.ExplicitConstants.ExplicitConstantsFormInteger
import P.SzpiroConjecture.ExplicitConstants.SzpiroAndJHeightOverField
import P.DiophantineApplications.PowerFreeValueDensities.ShortBoxDensity
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace Arithmetic.AckermannBounds.NatAddToCompTheory

open Corollaries OfNatLeAbsPosTheory SquareValuesAndRationalDistances

def maxSzpiroIndex_4 (_ : Unit) :=
  (maxSzpiroIndex_3, maxSzpiroIndex_2, maxSzpiroIndex,
    corollariesInProof_53, maxInProof_27, maxInProof_19,
    corollariesInProof_62, szpiroIndexInProof, szpiroFieldSharpConst,
    corollariesInProof_40, corollariesInProof_37, szpiroIndexInProof_2)

def rangeInProof_116 (_ : Unit) :=
  (NatMulToCompTheory.computableInProof_17, NatMulToCompTheory.rangeInProof_25, NatMulToCompTheory.rangeInProof_44,
    NatMulToCompTheory.rangeInProof_58, NatMulToCompTheory.computableInProof_16, NatMulToCompTheory.rangeComputable,
    NatMulToCompTheory.rangeInProof_39, NatMulToCompTheory.rangeInProof_54, NatMulToCompTheory.rangeInProof_53,
    NatMulToCompTheory.computableInProof_20, factorialRange_7, maxInProof_51)

def maxRange_8 (_ : Unit) :=
  (fermatExponentBound, goormaghtighMax, corollariesInProof_160,
    rangeInProof_21, integralMultipleIndexBound, maxMaxFactorial,
    maxRangeFactorial, corollariesInProof_61, corollariesInProof_41,
    EffectiveNumberFieldBounds.jumpInProof_5, EffectiveNumberFieldBounds.rangeInProof_9, EffectiveNumberFieldBounds.valueRunBound)

def updateCondition_4 (_ : Unit) :=
  (PowerFreeValues.powerFreeBoxThreshold, PowerFreeValues.powerFreeDyadicThreshold, PowerFreeValues.powerFreeShortIntervalThreshold,
    PowerFreeValues.squarefreeShortIntervalThreshold, corollariesInProof_128, corollariesInProof_117,
    corollariesInProof_172, factorialRange_6, primitiveDivisorThreshold,
    powerProgressionBound, corollariesInProof_98, corollariesInProof_142)

def maxFactorialExplicitInequalities (_ : Unit) :=
  (sIntegralMultipleConstant, rangeInProof_38, logMax_8,
    maxRange_4, rangeFactorial_10, corollariesInProof_87,
    corollariesInProof_89, corollariesInProof_150, maxFactorial_2,
    maxFactorial_3, PreperiodicPoints.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_9, DivisorsPowLogLeSelfTheory.logInProof_57)

def logInProof_123 (_ : Unit) :=
  (DivisorsPowLogLeSelfTheory.logInProof_55)

theorem computableGt_126 :
    Computable fun p : ℕ × ℕ × ℕ => arithmeticInProof_131 p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (PolynomialAbcCorollaries.ExplicitInequalitiesImpl.computableGt_53.2.1.comp .fst (Computable.snd.comp .snd))

theorem computableGt_278 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => arithmeticInProof_91 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computableGt_108 ExplicitConstantsForm.primrecLamIdentity.to_comp

theorem computableGt_250 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => polyValueAbcConstant p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computableGt_58 ExplicitConstantsForm.primrecSharpConstant.to_comp

theorem computableInProof_129 : Computable (EffectiveNumberFieldBounds.jumpInProof_5 arithmeticInProof_91) :=
  (EffectiveNumberFieldBounds.computableJump computableGt_278).2.1

theorem computableInProof_87 : Computable (EffectiveNumberFieldBounds.valueRunBound polyValueAbcConstant) :=
  (EffectiveNumberFieldBounds.computableJump computableGt_250).1

theorem computableGtUpdateCondition_2 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      PowerFreeValues.powerFreeShortIntervalThreshold arithmeticInProof_131 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (PowerFreeValues.computableCondition_53 _ computableGt_126).1

theorem computableGtUpdateCondition :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      PowerFreeValues.powerFreeBoxThreshold polyValueAbcConstant x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  PowerFreeValues.computableCondition_63 _ computableGt_250

theorem computableInProof_32 : Computable (maxSzpiroIndex ExplicitConstantsForm.integerConstant) :=
  (computableCondition_68 _ ExplicitConstantsForm.primrecIntegerConstant.to_comp).2.2.1

theorem szpiroConjectureConstantComputable : Computable₂ (szpiroFieldSharpConst ExplicitConstantsForm.sharpConstant) :=
  (computableSzpiroIndex _ ExplicitConstantsForm.primrecSharpConstant.to_comp).2.1

end Arithmetic.AckermannBounds.NatAddToCompTheory
