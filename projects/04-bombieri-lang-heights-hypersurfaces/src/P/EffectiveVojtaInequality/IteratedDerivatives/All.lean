module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.ExpansionValuationCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition5
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition10
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition12
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition9
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition11
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition3
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition4
public import P.EffectiveVojtaInequality.IteratedDerivatives.InsertRange
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition6
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition7
public import P.EffectiveVojtaInequality.IteratedDerivatives.DualIndep
public import P.EffectiveVojtaInequality.IteratedDerivatives.VerticalDual
public import P.EffectiveVojtaInequality.IteratedDerivatives.ValuationConditionHsize
public import P.EffectiveVojtaInequality.IteratedDerivatives.HGGBGt
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition8

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives.CardSubmoduleCondition_3

theorem expansionVertical : LiftProCondition := expansionValuationCondition

theorem liftCondition_77 : LiftCondition_117 := liftCondition_100

theorem liftCondition_69 : LiftCondition_112 := liftCondition_157

theorem liftCondition_73 : LiftCondition_122 := liftCondition_106

theorem liftCondition_67 : LiftCondition_99 := liftCondition_87

theorem liftCondition_51 : LiftCondition_19 := liftCondition_108

theorem liftCondition_80 : LiftCondition_111 := liftCondition_102

theorem liftCondition_53 : LiftCondition_49 := liftCondition_188

theorem insertRange_4 : CharZeroPointCondition_5 := insertRange_6

theorem liftCondition_76 : LiftCondition_102 := liftCondition_127

theorem liftCondition_49 : LiftCondition_45 := liftCondition_119

theorem dualIndep : LiftHeightTransferCondition_3 := dualIndep_2

theorem verticalDual : LiftHeightTransferCondition_2 := verticalDual_2

theorem arithmeticInProof_94 : LiftHeightTransferCondition_4 := valuationConditionHsize

theorem valuesPoints : LiftHeightTransferCondition_5 := hGGBGt_2

theorem liftCondition_47 : LiftCondition_10 := liftCondition_152

theorem all : LiftProCondition ∧
    LiftCondition_117 ∧
    LiftCondition_112 ∧
    LiftCondition_122 ∧
    LiftCondition_99 ∧
    LiftCondition_19 ∧
    LiftCondition_111 ∧
    LiftCondition_49 ∧
    CharZeroPointCondition_5 ∧
    LiftCondition_102 ∧
    LiftCondition_45 ∧
    LiftHeightTransferCondition_3 ∧
    LiftHeightTransferCondition_2 ∧
    LiftHeightTransferCondition_4 ∧
    LiftHeightTransferCondition_5 ∧
    LiftCondition_10 :=
  ⟨expansionValuationCondition,
    liftCondition_100,
    liftCondition_157,
    liftCondition_106,
    liftCondition_87,
    liftCondition_108,
    liftCondition_102,
    liftCondition_188,
    insertRange_6,
    liftCondition_127,
    liftCondition_119,
    dualIndep_2,
    verticalDual_2,
    valuationConditionHsize,
    hGGBGt_2,
    liftCondition_152⟩

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives.CardSubmoduleCondition_3
