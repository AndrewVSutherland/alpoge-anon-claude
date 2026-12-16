module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticFrameCondition
public import P.DiophantineApplications.CrossRatioHeights.EquivHeightOneSpectrum

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition

open NumberField

theorem finitePlaceCoeApply : NumberFieldFinitePlaceCondition_50 := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    Arithmetic.PreperiodicPoints.NumberFieldIntermediateField_14.finitePlaceEqFinrank_3 (K := F) (L := L) x hx

end Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
