import P.EffectiveLogDerivatives.AckermannBounds.ExistsSubalgebraAlgebraicIndependent
import P.EffectiveLogDerivatives.AckermannBounds.AlgebraicIndependentIdentity
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities

namespace AbelianSetting

open Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds ExplicitAbelianVarieties

def RootAckCondition : Prop := GroundNumberFieldCondition_9 ∧ (AbelianVarietyCondition_2 fun g d => _root_.ack 9 (g + d + 5)) ∧
  (IsDenseSubmoduleCondition fun g d => _root_.ack 9 (g + d + 5)) ∧ IsDenseSubmoduleCondition_2 fun g d => _root_.ack 9 (g + d + 5)

theorem namedSizes (h : ThetaHeights.CMFieldPropertiesRangeSumCondition) : RootAckCondition := by
  obtain ⟨uniformMordellCountSharpEqRoot, named, sizes, mono⟩ := h
  have good := FamAlgOfSizeCondition_4.valuationCondition_20
  have low := FamAlgOfSizeCondition_4.jumpLeRoot 4
  generalize FamAlgOfSizeCondition_4.existsSubalgebraAlgebraicIndependent = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => jump K (n + t)) (fun t n => jump K (n + t)) (TwoPosCastLeTheory.algebraicIndependentIdentity good)
  have le (g d : ℕ) := ((sizes _ _).2 (jump K) good.jumpImpl (fun t n => (congrArg (jump K) (add_comm n t)).le)
    (fun t n => (congrArg (jump K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨uniformMordellCountSharpEqRoot, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end AbelianSetting
