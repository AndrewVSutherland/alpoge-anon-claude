import P.EffectiveHeightBounds.SkolemAndPositivity.ClassFormExistsClassFormCount2
import P.EffectiveHeightBounds.SkolemAndPositivity.HNComputable
import P.EffectiveHeightBounds.SkolemAndPositivity.NatDegreeLeRfl
import P.EffectiveHeightBounds.SkolemAndPositivity.AlgebraMapLam
import P.EffectiveHeightBounds.SkolemAndPositivity.HformIntCastIm
import P.EffectiveHeightBounds.SkolemAndPositivity.Hform
import P.EffectiveHeightBounds.SkolemAndPositivity.HformObt

namespace Arithmetic.Roth.Positivity

theorem classFormExistsClassFormCount (signThresholdEffective_3 : SignThresholdEffective) (computableCondition_150 : ComputableCondition_30)
    (computableCondition_149 : ComputableCondition_17) (computableCondition_151 : ComputableCondition_43) :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive :=
  classFormExistsClassFormCount_2 natDegreeLeRfl hformFactorialPos hformHconj
    hformIntCastIm (hform_2 (hformHconj natDegreeLeRfl
      hformFactorialPos)) hformObt signThresholdEffective_3 computableCondition_150 computableCondition_149 computableCondition_151 idealHN
    hNComputable initEqZeroOrPos

end Arithmetic.Roth.Positivity
