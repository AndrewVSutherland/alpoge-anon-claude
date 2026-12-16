import P.PointedCurveHeights.CurvesDiscsAndForms.ValuationSubringValuationCondition2

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
open GenusImpl.MetricBallCondition

structure RestrictIsOpenBaseSecData : Prop where
  orderInProof : TopologicalSpaceMeromorphicAt
  cells : GenusImpl.NormalForms.TopIntSmulSubData
  freeRingFilterCondition : MetricDistPData
  tableInProof_2 : IsUnitSmallCondition_2
  cellsInProof : ModelValuationSubringCondition_2
  arithmeticCondition_7 : ForAllDataCondition
  cellsInProof_2 : LenValuationConditionCondition
  cellsInProof_5 : SubalgebraDifferentiableOnCondition
  cellsInProof_4 : SubsemiringDepHahnSeriesCondition
  cellsInProof_6 : IsUnitSmallCondition_5

def ArithmeticGeneratorsCondition_17 : Prop := RestrictIsOpenBaseSecData → FiniteTypeIsAdmissibleCondition_2

def ArithmeticGeneratorsCondition_21 : Prop := RestrictIsOpenBaseSecData → IsUnitSmallCondition_3

def ArithmeticGeneratorsCondition_30 : Prop := RestrictIsOpenBaseSecData → IsUnitSmallCondition_3 → EvalIdentityFormsCondition

def ArithmeticGeneratorsCondition_12 : Prop := RestrictIsOpenBaseSecData → EvalIdentityFormsCondition → ValuationSubringValuationCondition_13

def ArithmeticGeneratorsCondition_16 : Prop := RestrictIsOpenBaseSecData → ValuationSubringIccCondition

def ArithmeticGeneratorsCondition_20 : Prop := RestrictIsOpenBaseSecData → ValuationSubringValuationCondition_12

def ArithmeticGenusCondition_2 : Prop := RestrictIsOpenBaseSecData → FiniteTypeIsAdmissibleCondition_2 → IsUnitSmallCondition_3 → EvalIdentityFormsCondition → ValuationSubringValuationCondition_13 → ValuationSubringIccCondition →
    ValuationSubringValuationCondition_12 → CellFiniteTypeCondition

structure BirationalData : Prop where
  cellsInProof_15 : ArithmeticGeneratorsCondition_17
  cellsInProof_12 : ArithmeticGeneratorsCondition_21
  cellsInProof_16 : ArithmeticGeneratorsCondition_30
  cellsInProof_18 : ArithmeticGeneratorsCondition_12
  cellsInProof_26 : ArithmeticGeneratorsCondition_16
  cellsInProof_20 : ArithmeticGeneratorsCondition_20
  genusRootArithmetic : ArithmeticGenusCondition_2

theorem BirationalData.top (h : BirationalData) (aevalEqZero_7 : RestrictIsOpenBaseSecData) : CellFiniteTypeCondition := by
  have cellsInProof_15 : FiniteTypeIsAdmissibleCondition_2 := h.cellsInProof_15 aevalEqZero_7
  have cellsInProof_12 : IsUnitSmallCondition_3 := h.cellsInProof_12 aevalEqZero_7
  have cellsInProof_16 : EvalIdentityFormsCondition := h.cellsInProof_16 aevalEqZero_7 cellsInProof_12
  have cellsInProof_18 : ValuationSubringValuationCondition_13 := h.cellsInProof_18 aevalEqZero_7 cellsInProof_16
  have cellsInProof_26 : ValuationSubringIccCondition := h.cellsInProof_26 aevalEqZero_7
  have cellsInProof_20 : ValuationSubringValuationCondition_12 := h.cellsInProof_20 aevalEqZero_7
  have genusRootArithmetic : CellFiniteTypeCondition := h.genusRootArithmetic aevalEqZero_7 cellsInProof_15 cellsInProof_12 cellsInProof_16 cellsInProof_18
    cellsInProof_26 cellsInProof_20
  exact genusRootArithmetic

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
