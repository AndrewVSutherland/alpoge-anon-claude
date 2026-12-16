import P.PointedCurveHeights.CurvesDiscsAndForms.OrderOneCentersIsolated

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

structure NormedAddCommGroupInnerProduct_4 : Prop where
  extensionsInProof_5 : CoeffCoeffConditionCondition
  genusInProof_2 : CoeffConditionAlgEquivCondition
  root : SubmonoidMatrixSubmoduleIdealData
  genusInProof : IsAdmissibleCoeffCondition
  move : PhaseMapZeroEvenPhaseData
  extensionsInProof : SubalgebraOrderCondition
  relation : CoprimeCoeffConditionCondition
  pair : Pair
  generate : GenerateImpl
  extensionsInProof_7 : CharZeroAbsoluteValueCondition_12

structure TopIntSmulSubData : Prop where
  rootIff : NormedAddCommGroupInnerProduct_4
  extensionsInProof_2 : IsUnitSmallCondition
  extensionsInProof_8 : IsUnitSmallCondition_4
  polynomialIdentity_7 : FiniteDimensionalCharZeroCondition
  normLePadicAlgCl : CoeffFrameCondition
  normalForm : MvPolynomialHouseExpHouseData
  genusInProof_3 : IsAdmissibleSmallCondition
  mulEqMapMatrix : IsLocalRingIsAdicCompleteCondition
  extensionsInProof_6 : IsAlgClosedFaithfulSMulCondition
  extensions : IsDomainIsDiscreteValuationRing_5
  model : ModelInProof
  existsDominatesLocalRing : ContDiffOnContinuousOnCondition
  powMemO : SubmoduleUnivCondition
  constantInProof : IsAdmissibleNotInPrimeCondition
  strictValuation : CharZeroValuationSubringCondition_2
  extensionsInProof_3 : IsAlgClosedIsAdmissibleCondition
  extensionsInProof_9 : IsDomainIsUnitCondition_2
  extensionsInProof_4 : NumberFieldSubalgebraCondition_25
  extensionsInProof_10 : SubalgebraAbsoluteValueCondition_3

def ArithmeticGenusCondition_3 : Prop := CoeffCoeffConditionCondition → CoeffConditionAlgEquivCondition

def PolynomialAevalCondition : Prop := CoeffCoeffConditionCondition → CoeffConditionAlgEquivCondition → SubmonoidMatrixSubmoduleIdealData

def ArithmeticGenusCondition_10 : Prop := CoeffConditionAlgEquivCondition → IsAdmissibleCoeffCondition

def LocalCondition : Prop := CoeffConditionAlgEquivCondition → IsAdmissibleCoeffCondition → PhaseMapZeroEvenPhaseData

def ArithmeticGenusCondition_14 : Prop := IsAdmissibleCoeffCondition → SubalgebraOrderCondition

def AvoidsCentersCondition_2 : Prop := IsAdmissibleCoeffCondition → SubalgebraOrderCondition → CoprimeCoeffConditionCondition

def PairGenerateCondition : Prop := IsAdmissibleCoeffCondition → CoprimeCoeffConditionCondition → Pair → GenerateImpl

def ArithmeticGenusCondition_21 : Prop := IsAdmissibleCoeffCondition → CoprimeCoeffConditionCondition → CharZeroAbsoluteValueCondition_8 → CharZeroAbsoluteValueCondition_12

def ArithmeticGenusCondition_15 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition

def ArithmeticGenusCondition_35 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → IsUnitSmallCondition_4

def ArithmeticConditionCondition_21 : Prop := NormedAddCommGroupInnerProduct_4 → FiniteDimensionalCharZeroCondition

def FilterConditionFreeRingCondition : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → FiniteDimensionalCharZeroCondition → CoeffFrameCondition

def LiftCondition_96 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → MvPolynomialHouseExpHouseData

def ArithmeticGenusCondition_24 : Prop := NormedAddCommGroupInnerProduct_4 → MvPolynomialHouseExpHouseData → IsAdmissibleSmallCondition

def ArithmeticGenusCondition_25 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → IsUnitSmallCondition_4 → FiniteDimensionalCharZeroCondition → MvPolynomialHouseExpHouseData → IsLocalRingIsAdicCompleteCondition

def OrderOneCentersIsolatedCondition_3 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → IsUnitSmallCondition_4 → CoeffFrameCondition → OrderOneCentersIsolated → IsAlgClosedFaithfulSMulCondition

def RegularModelCondition : Prop := NormedAddCommGroupInnerProduct_4 → ModelInProof

def ModelCondition_8 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → IsAdmissibleSmallCondition → IsLocalRingIsAdicCompleteCondition → IsDomainIsDiscreteValuationRing_5 → ModelInProof → ContDiffOnContinuousOnCondition

def FramesCondition_3 : Prop := NormedAddCommGroupInnerProduct_4 → IsCompactIndLinearIndependentYData

def ArithmeticCondition_117 : Prop := NormedAddCommGroupInnerProduct_4 → IsUnitSmallCondition → IsAdmissibleSmallCondition → IsDomainIsDiscreteValuationRing_5 → ModelInProof → ContDiffOnContinuousOnCondition → IsCompactIndLinearIndependentYData → SubmoduleUnivCondition

def ArithmeticGenusCondition_23 : Prop := NormedAddCommGroupInnerProduct_4 → IsAdmissibleNotInPrimeCondition

def ArithmeticGenusCondition_13 : Prop := NormedAddCommGroupInnerProduct_4 → CharZeroValuationSubringCondition_2

def ArithmeticGenusCondition_32 : Prop := NormedAddCommGroupInnerProduct_4 → IsAlgClosedIsAdmissibleCondition

def ArithmeticGenusCondition_29 : Prop := NormedAddCommGroupInnerProduct_4 → CharZeroValuationSubringCondition_2 → IsAlgClosedIsAdmissibleCondition → IsDomainIsUnitCondition_2

def ModelCondition_10 : Prop := NormedAddCommGroupInnerProduct_4 → MvPolynomialHouseExpHouseData → IsAdmissibleSmallCondition → ModelInProof → IsAlgClosedIsAdmissibleCondition → NumberFieldSubalgebraCondition_25

def ArithmeticGenusCondition_17 : Prop := NormedAddCommGroupInnerProduct_4 → SubalgebraAbsoluteValueCondition_3

structure BirationalData : Prop where
  extensionsInProof_5 : CoeffCoeffConditionCondition
  genusInProof_2 : ArithmeticGenusCondition_3
  root : PolynomialAevalCondition
  genusInProof : ArithmeticGenusCondition_10
  move : LocalCondition
  extensionsInProof : ArithmeticGenusCondition_14
  relation : AvoidsCentersCondition_2
  pair : Pair
  extensionsInProof_11 : CharZeroAbsoluteValueCondition_8
  generate : PairGenerateCondition
  extensionsInProof_7 : ArithmeticGenusCondition_21
  extensionsInProof_2 : ArithmeticGenusCondition_15
  extensionsInProof_8 : ArithmeticGenusCondition_35
  polynomialIdentity_7 : ArithmeticConditionCondition_21
  normLePadicAlgCl : FilterConditionFreeRingCondition
  normalForm : LiftCondition_96
  genusInProof_3 : ArithmeticGenusCondition_24
  mulEqMapMatrix : ArithmeticGenusCondition_25
  framesInProof_3 : OrderOneCentersIsolated
  extensionsInProof_6 : OrderOneCentersIsolatedCondition_3
  extensions : IsDomainIsDiscreteValuationRing_5
  model : RegularModelCondition
  existsDominatesLocalRing : ModelCondition_8
  differentiableOnIdentity_2 : FramesCondition_3
  powMemO : ArithmeticCondition_117
  constantInProof : ArithmeticGenusCondition_23
  strictValuation : ArithmeticGenusCondition_13
  extensionsInProof_3 : ArithmeticGenusCondition_32
  extensionsInProof_9 : ArithmeticGenusCondition_29
  extensionsInProof_4 : ModelCondition_10
  extensionsInProof_10 : ArithmeticGenusCondition_17

theorem BirationalData.top (s : BirationalData) : TopIntSmulSubData := by
  have extensionsInProof_5 : CoeffCoeffConditionCondition := s.extensionsInProof_5
  have genusInProof_2 : CoeffConditionAlgEquivCondition := s.genusInProof_2 extensionsInProof_5
  have root : SubmonoidMatrixSubmoduleIdealData := s.root extensionsInProof_5 genusInProof_2
  have genusInProof : IsAdmissibleCoeffCondition := s.genusInProof genusInProof_2
  have move : PhaseMapZeroEvenPhaseData := s.move genusInProof_2 genusInProof
  have extensionsInProof : SubalgebraOrderCondition := s.extensionsInProof genusInProof
  have relation : CoprimeCoeffConditionCondition := s.relation genusInProof extensionsInProof
  have pair : Pair := s.pair
  have extensionsInProof_11 : CharZeroAbsoluteValueCondition_8 := s.extensionsInProof_11
  have generate : GenerateImpl := s.generate genusInProof relation pair
  have extensionsInProof_7 : CharZeroAbsoluteValueCondition_12 := s.extensionsInProof_7 genusInProof relation extensionsInProof_11
  have rootIff : NormedAddCommGroupInnerProduct_4 :=
    ⟨extensionsInProof_5, genusInProof_2, root, genusInProof, move, extensionsInProof, relation, pair, generate, extensionsInProof_7⟩
  have extensionsInProof_2 : IsUnitSmallCondition := s.extensionsInProof_2 rootIff
  have extensionsInProof_8 : IsUnitSmallCondition_4 := s.extensionsInProof_8 rootIff extensionsInProof_2
  have polynomialIdentity_7 : FiniteDimensionalCharZeroCondition := s.polynomialIdentity_7 rootIff
  have normLePadicAlgCl : CoeffFrameCondition := s.normLePadicAlgCl rootIff extensionsInProof_2 polynomialIdentity_7
  have normalForm : MvPolynomialHouseExpHouseData := s.normalForm rootIff extensionsInProof_2
  have genusInProof_3 : IsAdmissibleSmallCondition := s.genusInProof_3 rootIff normalForm
  have mulEqMapMatrix : IsLocalRingIsAdicCompleteCondition := s.mulEqMapMatrix
    rootIff extensionsInProof_2 extensionsInProof_8 polynomialIdentity_7 normalForm
  have framesInProof_3 : OrderOneCentersIsolated := s.framesInProof_3
  have extensionsInProof_6 : IsAlgClosedFaithfulSMulCondition := s.extensionsInProof_6
    rootIff extensionsInProof_2 extensionsInProof_8 normLePadicAlgCl framesInProof_3
  have extensions : IsDomainIsDiscreteValuationRing_5 := s.extensions
  have model : ModelInProof := s.model rootIff
  have existsDominatesLocalRing : ContDiffOnContinuousOnCondition := s.existsDominatesLocalRing
    rootIff extensionsInProof_2 genusInProof_3 mulEqMapMatrix extensions model
  have differentiableOnIdentity_2 : IsCompactIndLinearIndependentYData := s.differentiableOnIdentity_2 rootIff
  have powMemO : SubmoduleUnivCondition := s.powMemO
    rootIff extensionsInProof_2 genusInProof_3 extensions model existsDominatesLocalRing differentiableOnIdentity_2
  have constantInProof : IsAdmissibleNotInPrimeCondition := s.constantInProof rootIff
  have strictValuation : CharZeroValuationSubringCondition_2 := s.strictValuation rootIff
  have extensionsInProof_3 : IsAlgClosedIsAdmissibleCondition := s.extensionsInProof_3 rootIff
  have extensionsInProof_9 : IsDomainIsUnitCondition_2 := s.extensionsInProof_9 rootIff strictValuation extensionsInProof_3
  have extensionsInProof_4 : NumberFieldSubalgebraCondition_25 := s.extensionsInProof_4
    rootIff normalForm genusInProof_3 model extensionsInProof_3
  have extensionsInProof_10 : SubalgebraAbsoluteValueCondition_3 := s.extensionsInProof_10 rootIff
  have cells : TopIntSmulSubData :=
    ⟨rootIff, extensionsInProof_2, extensionsInProof_8, polynomialIdentity_7, normLePadicAlgCl, normalForm, genusInProof_3, mulEqMapMatrix, extensionsInProof_6, extensions,
      model, existsDominatesLocalRing, powMemO, constantInProof, strictValuation, extensionsInProof_3, extensionsInProof_9, extensionsInProof_4, extensionsInProof_10⟩
  exact cells

end Arithmetic.MilnorWood.GenusImpl.NormalForms
