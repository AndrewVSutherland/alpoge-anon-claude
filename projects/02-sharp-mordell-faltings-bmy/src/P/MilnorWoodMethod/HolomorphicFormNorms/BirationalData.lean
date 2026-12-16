import P.PointedCurveHeights.CurvesDiscsAndForms.ValuationSubringValuationCondition

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)

def ArithmeticGenusCondition_12 : Prop := ForAllDataCondition → LenValuationConditionCondition

def ArithmeticGenusCondition_28 : Prop := MonicNatDegreeCondition → AnalyticAtSeparableCondition → ForAllDataCondition → FiniteDimensionalAlgebraMapCondition_2

def ArithmeticGenusCondition_34 : Prop := TopIntSmulSubData → SubsemiringDepHahnSeriesCondition

def ArithmeticGenusCondition_4 : Prop := TopIntSmulSubData → ForAllDataCondition → SubalgebraDifferentiableOnCondition → SubsemiringDepHahnSeriesCondition → FiniteTypeIsAdmissibleCondition

def ArithmeticGenusCondition_18 : Prop := TopIntSmulSubData → FiniteDimensionalAlgebraMapCondition_2 → IsUnitSmallCondition_5

def GroundValConditionCondition : Prop := TopIntSmulSubData → IsUnitSmallCondition_5 → SubgroupCoreConditionCondition

def ArithmeticGenusCondition_7 : Prop := SubgroupCoreConditionCondition → CardNatAbsCondition

def ArithmeticGenusCondition_30 : Prop := TopIntSmulSubData → ValuationSubringIccCondition_2

def ArithmeticGenusCondition_26 : Prop := TopIntSmulSubData → ValuationSubringValuationCondition_15

def ArithmeticGenusCondition_2 : Prop := TopologicalSpaceMeromorphicAt → TopIntSmulSubData → ModelValuationSubringCondition_2 → ForAllDataCondition → LenValuationConditionCondition → FiniteTypeIsAdmissibleCondition → IsUnitSmallCondition_5 → SubgroupCoreConditionCondition → CardNatAbsCondition → ValuationSubringIccCondition_2 → ValuationSubringValuationCondition_15 → CellFiniteTypeCondition

structure BirationalData : Prop where
  cellsInProof : ModelValuationSubringCondition_2
  arithmeticCondition_7 : ForAllDataCondition
  cellsInProof_2 : ArithmeticGenusCondition_12
  cellsInProof_14 : ArithmeticGenusCondition_28
  cellsInProof_5 : SubalgebraDifferentiableOnCondition
  cellsInProof_4 : ArithmeticGenusCondition_34
  cellsInProof_3 : ArithmeticGenusCondition_4
  cellsInProof_6 : ArithmeticGenusCondition_18
  formsImpl : GroundValConditionCondition
  size : ArithmeticGenusCondition_7
  cellsInProof_25 : ArithmeticGenusCondition_30
  cellsInProof_22 : ArithmeticGenusCondition_26
  genusRootArithmetic : ArithmeticGenusCondition_2

theorem filterCells (orderInProof : TopologicalSpaceMeromorphicAt) (cells : TopIntSmulSubData) (nestedInProof : MonicNatDegreeCondition) (filterInProof_8 : AnalyticAtSeparableCondition) (h : BirationalData) :
    CellFiniteTypeCondition := by
  have cellsInProof : ModelValuationSubringCondition_2 := h.cellsInProof
  have arithmeticCondition_7 : ForAllDataCondition := h.arithmeticCondition_7
  have cellsInProof_2 : LenValuationConditionCondition := h.cellsInProof_2 arithmeticCondition_7
  have cellsInProof_14 : FiniteDimensionalAlgebraMapCondition_2 := h.cellsInProof_14 nestedInProof filterInProof_8 arithmeticCondition_7
  have cellsInProof_5 : SubalgebraDifferentiableOnCondition := h.cellsInProof_5
  have cellsInProof_4 : SubsemiringDepHahnSeriesCondition := h.cellsInProof_4 cells
  have cellsInProof_3 : FiniteTypeIsAdmissibleCondition := h.cellsInProof_3 cells arithmeticCondition_7 cellsInProof_5 cellsInProof_4
  have cellsInProof_6 : IsUnitSmallCondition_5 := h.cellsInProof_6 cells cellsInProof_14
  have formsImpl : SubgroupCoreConditionCondition := h.formsImpl cells cellsInProof_6
  have size : CardNatAbsCondition := h.size formsImpl
  have cellsInProof_25 : ValuationSubringIccCondition_2 := h.cellsInProof_25 cells
  have cellsInProof_22 : ValuationSubringValuationCondition_15 := h.cellsInProof_22 cells
  have genusRootArithmetic : CellFiniteTypeCondition := h.genusRootArithmetic orderInProof cells cellsInProof arithmeticCondition_7 cellsInProof_2 cellsInProof_3 cellsInProof_6 formsImpl size cellsInProof_25 cellsInProof_22
  exact genusRootArithmetic

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
