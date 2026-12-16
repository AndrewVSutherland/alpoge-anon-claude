import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm2
import P.PointedCurveHeights.CurvesDiscsAndForms.PosExistsNatOneDivLt
import P.PointedCurveHeights.CurvesDiscsAndForms.AckGt

namespace Arithmetic.MilnorWood.MarkedCurves
open V V.EffectiveForm EqnLocallyOpensToBaseData TupleHeightInequality

theorem jumpAck_3 (valuationConditionEffectiveForm : ValuationConditionJumpCondition_3) (descendsImpl : SubmoduleSystemBasisSubmoduleRetData) : ChainLiftValidData (jump^[13] (ack 4)^[5]) PairHeightWith := by
  have h := valuationConditionAck_2.valuationConditionEffectiveForm 10
  have height := Cone.jumpInProof_12 TupleHeightInequality.filterInProof_2 Cone.filterInProof_2 valuationConditionAck_2 Cone.towerLeAck_2
    SharpForm.towerCondition.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize jump^[10] (ack 4)^[5] = G at h height
  exact fun _ le => posSums CoversAndRothBounds.univIdentity_4 descendsImpl
    ⟨h.jumpImpl.jumpImpl, fun s => (h.jumpImpl.jumpImpl.powLeJump (i := 1) (by norm_num) s).trans (le s)⟩ (valuationConditionEffectiveForm G h height)

theorem jumpLeAck_3 (s : ℕ) : jump^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (jumpLeAck (fun _ => le_rfl) 14 s).trans (ackBound_8 18 5 s)

end Arithmetic.MilnorWood.MarkedCurves
