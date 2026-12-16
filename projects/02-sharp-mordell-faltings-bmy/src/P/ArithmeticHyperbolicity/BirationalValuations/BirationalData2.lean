import P.ArithmeticHyperbolicity.BirationalValuations.Integral

namespace Arithmetic.SubmoduleSubmoduleCondition_3

def LiftSpanCondition : Prop :=
  CharZeroAlgebraicIndependent_13 → Integral

def ArithmeticCondition_484 : Prop :=
  BombieriLang.CharZeroModelCondition_3 → CharZeroIntermediateFieldCondition_48

def ArithmeticCondition_680 : Prop :=
  ValuationSubringValuationCondition_8 → CharZeroIntermediateFieldCondition_48 → CharZeroIntermediateFieldCondition_54

def IntegralCondition_2 : Prop :=
  Integral → CharZeroIntermediateFieldCondition_54 → ModelIntermediateFieldCondition

def CountingFieldsCondition : Prop :=
  BombieriLang.CharZeroIsAlgClosedCondition_27 → RingAutAlgebraicNumbersCondition

def SubringConditionCondition_4 : Prop :=
  TranscendentalValuationSubring → IsAlgClosedSubringCondition → ValuationSubringValuationCondition_10 → RingAutAlgebraicNumbersCondition → SubringCondition_5

def ArithmeticCondition_684 : Prop :=
  BombieriLang.IsLocalRingValuationSubringCondition → CharZeroIntermediateFieldCondition_53

def EndConditionCondition : Prop :=
  BombieriLang.PrimeCharPCondition_17 → BombieriLang.IsLocalRingValuationSubringCondition → CharZeroIntermediateFieldCondition_53 → EndCondition

def SubringConditionEndCondition : Prop :=
  BombieriLang.IsLocalRingValuationSubringCondition → IsAlgebraicValuationSubringCondition_3 → CharZeroFiniteDimensionalCondition_14 → RingAutAlgebraicNumbersCondition → SubringCondition_5 → EndCondition → CharZeroIsAlgClosedCondition_76 → SubmoduleValuationSubringCondition_2

def ArithmeticCondition_628 : Prop :=
  CharZeroAlgebraicIndependent_13 → CharZeroIsAlgClosedCondition_92

def CountingFieldsCondition_4 : Prop :=
  TranscendentalValuationSubring → IsAlgClosedSubringCondition → ValuationSubringValuationCondition_10 → CharZeroIsAlgClosedCondition_59

def ArithmeticCondition_641 : Prop :=
  BombieriLang.PrimeCharPCondition_17 → BombieriLang.IsLocalRingValuationSubringCondition → TranscendentalValuationSubring → RingAutAlgebraicNumbersCondition → CharZeroIsAlgClosedCondition_82

def ArithmeticCondition_675 : Prop :=
  TranscendentalValuationSubring → CharZeroFiniteDimensionalCondition_14 → SubmoduleValuationSubringCondition_2 → CharZeroIsAlgClosedCondition_92 → CharZeroFiniteDimensionalCondition_13 → CharZeroIsAlgClosedCondition_59 → CharZeroIsAlgClosedCondition_82 → CharZeroIsAlgClosedCondition_72

structure BirationalData : Prop where
  localFrameInProof_13 : CharZeroAlgebraicIndependent_13
  integral : LiftSpanCondition
  localFrameInProof_11 : ValuationSubringValuationCondition_8
  arithmeticCondition_156 : ArithmeticCondition_484
  arithmeticCondition_165 : ArithmeticCondition_680
  baseFieldInProof : IntegralCondition_2
  localFrameInProof_9 : TranscendentalValuationSubring
  radical : IsAlgClosedSubringCondition
  localFrameInProof_14 : ValuationSubringValuationCondition_10
  localFrameInProof_10 : IsAlgebraicValuationSubringCondition_3
  localFrameInProof_15 : CharZeroFiniteDimensionalCondition_14
  formallyUnramifiedLocalization : CountingFieldsCondition
  expSymEqLogBound : SubringConditionCondition_4
  arithmeticCondition_150 : ArithmeticCondition_684
  vertical : EndConditionCondition
  localFrameInProof_8 : CharZeroIsAlgClosedCondition_76
  localFrameInProof_7 : SubringConditionEndCondition
  arithmeticCondition_151 : ArithmeticCondition_628
  localFrameInProof_12 : CharZeroFiniteDimensionalCondition_13
  multiplicity : CountingFieldsCondition_4
  mvPolynomialInProof_84 : ArithmeticCondition_641
  arithmeticCondition_161 : ArithmeticCondition_675

theorem integralInProof_4 (s : BirationalData)
    (arithmeticInProof_100 : BombieriLang.CharZeroModelCondition_3)
    (compactnessInProof : BombieriLang.CharZeroIsAlgClosedCondition_27)
    (localFrame : BombieriLang.IsLocalRingValuationSubringCondition)
    (evaluation : BombieriLang.PrimeCharPCondition_17) :
    Integral ∧ CharZeroIsAlgClosedCondition_72 ∧ CharZeroIntermediateFieldCondition_54 ∧ ModelIntermediateFieldCondition := by
  have localFrameInProof_13 : CharZeroAlgebraicIndependent_13 :=
    s.localFrameInProof_13
  have integral : Integral :=
    s.integral localFrameInProof_13
  have localFrameInProof_11 : ValuationSubringValuationCondition_8 :=
    s.localFrameInProof_11
  have arithmeticCondition_156 : CharZeroIntermediateFieldCondition_48 :=
    s.arithmeticCondition_156 arithmeticInProof_100
  have arithmeticCondition_165 : CharZeroIntermediateFieldCondition_54 :=
    s.arithmeticCondition_165 localFrameInProof_11 arithmeticCondition_156
  have baseFieldInProof : ModelIntermediateFieldCondition :=
    s.baseFieldInProof integral arithmeticCondition_165
  have localFrameInProof_9 : TranscendentalValuationSubring :=
    s.localFrameInProof_9
  have radical : IsAlgClosedSubringCondition :=
    s.radical
  have localFrameInProof_14 : ValuationSubringValuationCondition_10 :=
    s.localFrameInProof_14
  have localFrameInProof_10 : IsAlgebraicValuationSubringCondition_3 :=
    s.localFrameInProof_10
  have localFrameInProof_15 : CharZeroFiniteDimensionalCondition_14 :=
    s.localFrameInProof_15
  have formallyUnramifiedLocalization : RingAutAlgebraicNumbersCondition :=
    s.formallyUnramifiedLocalization compactnessInProof
  have expSymEqLogBound : SubringCondition_5 :=
    s.expSymEqLogBound localFrameInProof_9 radical localFrameInProof_14 formallyUnramifiedLocalization
  have arithmeticCondition_150 : CharZeroIntermediateFieldCondition_53 :=
    s.arithmeticCondition_150 localFrame
  have vertical : EndCondition :=
    s.vertical evaluation localFrame arithmeticCondition_150
  have localFrameInProof_8 : CharZeroIsAlgClosedCondition_76 :=
    s.localFrameInProof_8
  have localFrameInProof_7 : SubmoduleValuationSubringCondition_2 :=
    s.localFrameInProof_7 localFrame localFrameInProof_10 localFrameInProof_15 formallyUnramifiedLocalization expSymEqLogBound vertical localFrameInProof_8
  have arithmeticCondition_151 : CharZeroIsAlgClosedCondition_92 :=
    s.arithmeticCondition_151 localFrameInProof_13
  have localFrameInProof_12 : CharZeroFiniteDimensionalCondition_13 :=
    s.localFrameInProof_12
  have multiplicity : CharZeroIsAlgClosedCondition_59 :=
    s.multiplicity localFrameInProof_9 radical localFrameInProof_14
  have mvPolynomialInProof_84 : CharZeroIsAlgClosedCondition_82 :=
    s.mvPolynomialInProof_84 evaluation localFrame localFrameInProof_9 formallyUnramifiedLocalization
  have arithmeticCondition_161 : CharZeroIsAlgClosedCondition_72 :=
    s.arithmeticCondition_161 localFrameInProof_9 localFrameInProof_15 localFrameInProof_7 arithmeticCondition_151 localFrameInProof_12 multiplicity mvPolynomialInProof_84
  exact ⟨integral, arithmeticCondition_161, arithmeticCondition_165, baseFieldInProof⟩

end Arithmetic.SubmoduleSubmoduleCondition_3
