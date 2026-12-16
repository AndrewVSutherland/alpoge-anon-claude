module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2
public import P.DiophantineApplications.BoundedHeightCurvePoints.LogBound

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IsDedekindDomain NumberField Real

theorem logBoundOneLt : NumberFieldPrimeCondition_21 := by
  intro F _ _ x p hp hdivImpl
  refine ValuationLtOneIffDvdCoprimeOfNeTheory.logBound_394 x hp.one_lt.le fun w hw hwp => hdivImpl w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (Arithmetic.IsDedekindDomainHeightOneSpectrumTheory.valuationVAdd_2 F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end Arithmetic.Variants.ModularFormHeights
