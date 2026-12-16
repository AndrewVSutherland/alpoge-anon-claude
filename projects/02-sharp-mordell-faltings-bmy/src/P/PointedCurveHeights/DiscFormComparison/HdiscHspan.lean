import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation

theorem hdiscHspan : ArithmeticGeneratorsCondition_4 := by
  intro g r ε B hIoiEqENNReal F E _ _ _ _ _ hr A S hPolynomialMembership hred m hm
  obtain ⟨χ', -, hle⟩ := hIoiEqENNReal F E hr A Fin.elim0 S hPolynomialMembership (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, hspanImpl, hsmooth⟩ := hred w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, hspanImpl, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, hspanImpl⟩, h0, hENNRealGt⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using hspanImpl⟩, h0, hENNRealGt⟩
  · obtain ⟨⟨hneg, hspanImpl⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using hspanImpl⟩, h0, hint⟩

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
