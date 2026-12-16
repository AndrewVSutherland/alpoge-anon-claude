import P.EffectiveHeightBounds.SkolemAndPositivity.ClassFormExistsClassFormCount
import P.EffectiveHeightBounds.SkolemAndPositivity.SignThresholdEffective
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition3
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition2
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition4
import P.EffectiveHeightBounds.SkolemAndPositivity.FactorialSkolemPeriod

namespace Arithmetic.Roth.Positivity

theorem classFormExistsClassFormCount_3 :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive :=
  have trivSqZeroExt_11 : IsRecurrenceSkolemPeriodCondition := hformHconj natDegreeLeRfl hformFactorialPos
  have signThresholdEffective_3 : SignThresholdEffective := signThresholdEffective trivSqZeroExt_11 computableCondition_15
  have computableCondition_149 : ComputableCondition_17 := computableCondition_42 natDegreeLeRfl trivSqZeroExt_11 computableCondition_15 signThresholdEffective_3
  classFormExistsClassFormCount signThresholdEffective_3 computableCondition_30 computableCondition_149 (computableCondition_69 signThresholdEffective_3 computableCondition_149 computableCondition_58)

theorem classFormExists : ClassFormExists := classFormExistsClassFormCount_3.1

theorem classFormCount : ClassFormCount := classFormExistsClassFormCount_3.2.1

theorem signThresholdEffective_unconditional : SignThresholdEffective := classFormExistsClassFormCount_3.2.2.1

theorem positivityStableOrOscillating : PositivityStableOrOscillating := classFormExistsClassFormCount_3.2.2.2.1

theorem positivitySimpleDominant : PositivitySimpleDominant := classFormExistsClassFormCount_3.2.2.2.2.1

theorem positivityTame : PositivityTame := classFormExistsClassFormCount_3.2.2.2.2.2.1

theorem positivityOrderFive : PositivityOrderFive := classFormExistsClassFormCount_3.2.2.2.2.2.2

end Arithmetic.Roth.Positivity
