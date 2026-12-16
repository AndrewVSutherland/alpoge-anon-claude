import P.BombieriLangHeights.DivisorialModels.JumpGt
import P.BombieriLangHeights.DivisorialModels.JumpLeAck
import P.PointedCurveHeights.RootDifferenceHeights.Filter
import P.PointedCurveHeights.RootDifferenceHeights.AddSubmonoid

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds

theorem towerConditionAckCondition (p : BirationalData) (s : BoundCondition) (formsImpl : BasisDerivationCondition) :
    (TowerFactorials.TowerCondition_2 → AckCondition) ∧ (TowerFactorials.AbcStatementPairCondition_2 → AckCondition_12) :=
  have c := CurvesImpl.filterInProof_2
  have h := jumpGt p s univIdentity_4 c.finitePlace_8 (c.finitePlace_11 hrootsInjective univIdentity_4
    (pointsCondition_2 hrootsInjective univIdentity_4) c.finitePlace_8 (c.finitePlace_9 hrootsInjective)
    (c.finitePlace_7 hrootsInjective) c.curvesInProof) formsImpl valuationConditionAck_2 towerLeAck_3
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) jumpLeAck_5,
    fun v => h.2 v (fun g => ack 16 (g + 5)) jumpLeAck_5⟩

end Arithmetic.MilnorWood.TupleHeightInequality
