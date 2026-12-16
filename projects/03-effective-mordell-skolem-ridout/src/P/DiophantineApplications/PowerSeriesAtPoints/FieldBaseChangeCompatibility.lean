module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base
public import P.DiophantineApplications.CrossRatioHeights.FieldBaseChangeCompatibility

@[expose] public section

noncomputable section
namespace Corollaries.Curves

theorem fieldBaseChangeCompatibility : NumberFieldFinrankCondition_20 :=
  Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition.fieldBaseChangeCompatibility

end Corollaries.Curves
