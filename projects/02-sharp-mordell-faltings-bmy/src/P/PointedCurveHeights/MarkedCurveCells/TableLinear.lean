import P.PointedCurveHeights.CurvesDiscsAndForms.HeightTransfer

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

def TagConditionCondition : Prop := DegreeMvPolynomialCondition → MetricDistPData

def ArithmeticGeneratorsCondition_26 : Prop := DegreeMvPolynomialCondition → MetricDistPData → NumberFieldDenMvPolynomialCofData

def ArithmeticGeneratorsCondition_23 : Prop := DegreeMvPolynomialCondition → CharZeroIntermediateFieldCondition_2

def ArithmeticGeneratorsCondition_35 : Prop := DegreeMvPolynomialCondition → MetricDistPData → IsAdmissibleSubsemiringDepCondition

def ArithmeticGeneratorsCondition_8 : Prop := DegreeMvPolynomialCondition → MetricDistPData → IsAdmissibleSubsemiringDepCondition → IsDomainIsDiscreteValuationRing_6

def ArithmeticGeneratorsCondition_11 : Prop := DegreeMvPolynomialCondition → MetricDistPData → NumberFieldDenMvPolynomialCofData → IsAdmissibleSubsemiringDepCondition → IsDomainIsDiscreteValuationRing_6 → IsUnitSmallCondition_2

def ArithmeticGeneratorsCondition_18 : Prop := DegreeMvPolynomialCondition → CharZeroIntermediateFieldCondition_2 → MvPolynomialBoundedDegreeCondition_25

def HeightTransferCondition : Prop := DegreeMvPolynomialCondition → HeightTransferImpl

def ArithmeticGeneratorsCondition_29 : Prop := DegreeMvPolynomialCondition → MvPolynomialBoundedDegreeCondition_25 → MvPolynomialBoundedDegreeCondition_24

def ArithmeticGeneratorsCondition_15 : Prop := DegreeMvPolynomialCondition → MetricDistPData → MvPolynomialBoundedDegreeCondition_23

def HeightTransferCondition_58 : Prop := DegreeMvPolynomialCondition → MetricDistPData → CharZeroIntermediateFieldCondition_2 → IsAdmissibleSubsemiringDepCondition → HeightTransferImpl → CardConditionMvPolynomialCondition

def ArithmeticFixedDegreeCondition_2 : Prop := DegreeMvPolynomialCondition → IsAdmissibleSubsemiringDepCondition → MvPolynomialBoundedDegreeCondition_24 → MvPolynomialBoundedDegreeCondition_23 → CardConditionMvPolynomialCondition → PrimeCharPCondition_20

def ArithmeticGeneratorsCondition_19 : Prop := DegreeMvPolynomialCondition → MetricDistPData → IsAdmissibleSubsemiringDepCondition → MatrixAddRightEmbeddingData

def ArithmeticGeneratorsCondition_28 : Prop := DegreeMvPolynomialCondition → IsAdmissibleSubsemiringDepCondition → MatrixAddRightEmbeddingData → CellConditionSystemCondition_5

def ArithmeticGeneratorsCondition_10 : Prop := DegreeMvPolynomialCondition → MetricDistPData → IsAdmissibleSubsemiringDepCondition → MatrixAddRightEmbeddingData → CellNumberFieldCondition_2

def ArithmeticGeneratorsCondition_37 : Prop := DegreeMvPolynomialCondition → MetricDistPData → IsAdmissibleSubsemiringDepCondition → NumberFieldSubalgebraCondition_19

def ArithmeticGeneratorsCondition_2 : Prop := DegreeMvPolynomialCondition → IsAdmissibleSubsemiringDepCondition → MatrixAddRightEmbeddingData → CellNumberFieldCondition_2 → NumberFieldSubalgebraCondition_19 → CellSmallCondition

def ArithmeticGeneratorsCondition_3 : Prop := DegreeMvPolynomialCondition → IsAdmissibleSubsemiringDepCondition → MatrixAddRightEmbeddingData → CellConditionSystemCondition

def ArithmeticGeneratorsCondition_25 : Prop := DegreeMvPolynomialCondition → CellConditionSystemCondition_3

structure BirationalData : Prop where
  freeRingFilterCondition : TagConditionCondition
  tableInProof_4 : ArithmeticGeneratorsCondition_26
  linear : ArithmeticGeneratorsCondition_23
  tableInProof : ArithmeticGeneratorsCondition_35
  tableInProof_5 : ArithmeticGeneratorsCondition_8
  tableInProof_2 : ArithmeticGeneratorsCondition_11
  tableInProof_15 : ArithmeticGeneratorsCondition_18
  transfer : HeightTransferCondition
  tableInProof_8 : ArithmeticGeneratorsCondition_29
  tableInProof_7 : ArithmeticGeneratorsCondition_15
  tableInProof_9 : HeightTransferCondition_58
  existsMvPolynomialAeval_3 : ArithmeticFixedDegreeCondition_2
  table : ArithmeticGeneratorsCondition_19
  tableInProof_10 : ArithmeticGeneratorsCondition_28
  tableInProof_16 : ArithmeticGeneratorsCondition_10
  tableInProof_13 : ArithmeticGeneratorsCondition_37
  tableInProof_3 : ArithmeticGeneratorsCondition_2
  tableInProof_6 : ArithmeticGeneratorsCondition_3
  tableInProof_14 : ArithmeticGeneratorsCondition_25
  tableInProof_12 : CellDataCondition_2

theorem BirationalData.top (s : BirationalData)
    (coreInProof_3 : DegreeMvPolynomialCondition) : ArithmeticGenusCondition := by
  have freeRingFilterCondition : MetricDistPData := s.freeRingFilterCondition coreInProof_3
  have tableInProof_4 : NumberFieldDenMvPolynomialCofData := s.tableInProof_4 coreInProof_3 freeRingFilterCondition
  have linear : CharZeroIntermediateFieldCondition_2 := s.linear coreInProof_3
  have tableInProof : IsAdmissibleSubsemiringDepCondition := s.tableInProof coreInProof_3 freeRingFilterCondition
  have tableInProof_5 : IsDomainIsDiscreteValuationRing_6 := s.tableInProof_5 coreInProof_3 freeRingFilterCondition tableInProof
  have tableInProof_2 : IsUnitSmallCondition_2 := s.tableInProof_2
    coreInProof_3 freeRingFilterCondition tableInProof_4 tableInProof tableInProof_5
  have tableInProof_15 : MvPolynomialBoundedDegreeCondition_25 := s.tableInProof_15 coreInProof_3 linear
  have transfer : HeightTransferImpl := s.transfer coreInProof_3
  have tableInProof_8 : MvPolynomialBoundedDegreeCondition_24 := s.tableInProof_8 coreInProof_3 tableInProof_15
  have tableInProof_7 : MvPolynomialBoundedDegreeCondition_23 := s.tableInProof_7 coreInProof_3 freeRingFilterCondition
  have tableInProof_9 : CardConditionMvPolynomialCondition := s.tableInProof_9
    coreInProof_3 freeRingFilterCondition linear tableInProof transfer
  have existsMvPolynomialAeval_3 : PrimeCharPCondition_20 := s.existsMvPolynomialAeval_3
    coreInProof_3 tableInProof tableInProof_8 tableInProof_7 tableInProof_9
  have table : MatrixAddRightEmbeddingData := s.table coreInProof_3 freeRingFilterCondition tableInProof
  have tableInProof_10 : CellConditionSystemCondition_5 := s.tableInProof_10 coreInProof_3 tableInProof table
  have tableInProof_16 : CellNumberFieldCondition_2 := s.tableInProof_16
    coreInProof_3 freeRingFilterCondition tableInProof table
  have tableInProof_13 : NumberFieldSubalgebraCondition_19 := s.tableInProof_13 coreInProof_3 freeRingFilterCondition tableInProof
  have tableInProof_3 : CellSmallCondition := s.tableInProof_3
    coreInProof_3 tableInProof table tableInProof_16 tableInProof_13
  have tableInProof_6 : CellConditionSystemCondition := s.tableInProof_6 coreInProof_3 tableInProof table
  have tableInProof_14 : CellConditionSystemCondition_3 := s.tableInProof_14 coreInProof_3
  have tableInProof_12 : CellDataCondition_2 := s.tableInProof_12
  exact ⟨freeRingFilterCondition, tableInProof, tableInProof_2, table, existsMvPolynomialAeval_3, tableInProof_10, tableInProof_3, tableInProof_6, tableInProof_14, tableInProof_12⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
