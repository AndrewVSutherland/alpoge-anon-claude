import P.PointedCurveHeights.CurvesDiscsAndForms.ArithmeticGenusCondition

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open NormalForms

def ValuationCondition_35 : Prop := TopIntSmulSubData → valuationInProof

def FilterConditionFreeRingCondition_2 : Prop := TopIntSmulSubData → ValuationSubringPolynomialCondition_3 → valuationInProof → AlgHomFilterCondition

def ArithmeticGenusCondition_5 : Prop := TopIntSmulSubData → ScaleAlgebraMapCondition

def ArithmeticCondition_53 : Prop := TopIntSmulSubData → DepCardCondition

def ArithmeticGenusCondition_20 : Prop := TopIntSmulSubData → AlgHomFilterCondition → ScaleAlgebraMapCondition → DepCardCondition → CellConditionSystemCondition_4

def ArithmeticGenusCondition_31 : Prop := CoversAndRothBounds.NumberFieldFinitePlaceCondition → TopIntSmulSubData → ScaleAlgebraMapCondition → DepCardCondition → RingAutAlgebraicNumbersCondition → CellNumberFieldCondition

def ArithmeticGeneratorsCondition_2 : Prop := TopIntSmulSubData → ScaleAlgebraMapCondition → DepCardCondition → CellNumberFieldCondition → CellSmallCondition

def ModelConditionCondition_54 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → TopologicalSpaceTowerConstants_8

def ArithmeticGeneratorsCondition_3 : Prop := DepCardCondition → TopologicalSpaceTowerConstants_8 → CellConditionSystemCondition

structure BirationalData : Prop where
  maximalInProof : ValuationSubringPolynomialCondition_3
  algebraicIndependentIdentity : ValuationCondition_35
  maximal : FilterConditionFreeRingCondition_2
  nestedInProof_4 : ArithmeticGenusCondition_5
  primeConditionDepCoeff : ArithmeticCondition_53
  maximalInProof_2 : ArithmeticGenusCondition_20
  formallyUnramifiedLocalization : RingAutAlgebraicNumbersCondition
  maximalInProof_4 : ArithmeticGenusCondition_31
  tableInProof_3 : ArithmeticGeneratorsCondition_2
  sInfBoundedDegree : ModelConditionCondition_54
  tableInProof_6 : ArithmeticGeneratorsCondition_3
  maximalInProof_3 : CellConditionSystemCondition_2

theorem BirationalData.top (s : BirationalData)
    (bGt : ModelCondition)
    (orderInProof : TopologicalSpaceMeromorphicAt)
    (maximalInProof_5 : CoversAndRothBounds.NumberFieldFinitePlaceCondition)
    (cells : TopIntSmulSubData) : ArithmeticGenusCondition := by
  have maximalInProof : ValuationSubringPolynomialCondition_3 := s.maximalInProof
  have algebraicIndependentIdentity : valuationInProof := s.algebraicIndependentIdentity cells
  have maximal : AlgHomFilterCondition := s.maximal cells maximalInProof algebraicIndependentIdentity
  have nestedInProof_4 : ScaleAlgebraMapCondition := s.nestedInProof_4 cells
  have primeConditionDepCoeff : DepCardCondition := s.primeConditionDepCoeff cells
  have maximalInProof_2 : CellConditionSystemCondition_4 := s.maximalInProof_2
    cells maximal nestedInProof_4 primeConditionDepCoeff
  have formallyUnramifiedLocalization : RingAutAlgebraicNumbersCondition := s.formallyUnramifiedLocalization
  have maximalInProof_4 : CellNumberFieldCondition := s.maximalInProof_4
    maximalInProof_5 cells nestedInProof_4 primeConditionDepCoeff formallyUnramifiedLocalization
  have tableInProof_3 : CellSmallCondition := s.tableInProof_3
    cells nestedInProof_4 primeConditionDepCoeff maximalInProof_4
  have sInfBoundedDegree : TopologicalSpaceTowerConstants_8 := s.sInfBoundedDegree bGt orderInProof
  have tableInProof_6 : CellConditionSystemCondition := s.tableInProof_6 primeConditionDepCoeff sInfBoundedDegree
  have maximalInProof_3 : CellConditionSystemCondition_2 := s.maximalInProof_3
  exact ⟨maximalInProof_2, tableInProof_3, tableInProof_6, maximalInProof_3⟩

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
