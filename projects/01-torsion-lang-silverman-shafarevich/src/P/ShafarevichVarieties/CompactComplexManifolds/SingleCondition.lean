import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.ContDiffAtContDiffAtConst

namespace ProjectiveVarieties.Hodge

theorem singleCondition_2 : DetPullCondition → SingleCondition → ContDiffAtCondition_2 → ContDiffAtCondition_5 := fun _ _ dl _ _ _ _ _ G => ⟨NumberFieldIndepConditionCondition_3.contDiffAtIdentity G dl, fun _ _ _ _ _ => NumberFieldIndepConditionCondition_3.fderivEqZero, fun _ _ => NumberFieldIndepConditionCondition_3.mvPolynomialEqEval_2⟩

end ProjectiveVarieties.Hodge
