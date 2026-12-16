import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

namespace Arithmetic.MilnorWood.GenusImpl
open Cone NormalForms

def CellConditionSystemCondition : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → TopIntSmulSubData → CellCondition System.ModelCondition → SystemCharZeroCondition_2 → CellFiniteTypeCondition →
    IsDomainCharZeroCondition_2 → TopologicalSpaceEvalIdentity → CellCondition System.CharZeroIsPointCondition

def CellConditionSystemCondition_2 : Prop := CoversAndRothBounds.NumberFieldFinitePlaceCondition → PrimeCharPCondition_20 → CellCondition System.ModelCondition → CellCondition System.SubgroupCoreConditionCondition →
    SystemCondition (fun s => ack 18 (s + 5)) → CellSmallCondition → AckCondition_4 ∧ ArithmeticCondition_68

theorem ackCondition_11 (bGt : ModelCondition) (iooNeHasDerivAt : TopologicalSpaceMeromorphicAt) (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (cells : TopIntSmulSubData)
    (existsMvPolynomialAeval_3 : PrimeCharPCondition_20) (maximalInProof_2 : CellCondition System.ModelCondition) (zXConditionY : SystemCharZeroCondition_2) (existsSubalgebraDistCondition : CellFiniteTypeCondition)
    (towerImpl : IsDomainCharZeroCondition_2) (filterTop_2 : TopologicalSpaceEvalIdentity) (weights : CellConditionSystemCondition) (formsImpl : SystemCondition_2)
    (height : SystemCondition fun s => ack 18 (s + 5)) (cellInProof_5 : CellSmallCondition) (last : CellConditionSystemCondition_2) :
    AckCondition_4 ∧ ArithmeticCondition_68 :=
  last sumsImpl existsMvPolynomialAeval_3 maximalInProof_2 (fun g S Q co cell hg h => formsImpl Q (maximalInProof_2 g S Q co cell hg h)
    (weights bGt iooNeHasDerivAt cells maximalInProof_2 zXConditionY existsSubalgebraDistCondition towerImpl filterTop_2 g S Q co cell hg h)) height cellInProof_5

end Arithmetic.MilnorWood.GenusImpl
