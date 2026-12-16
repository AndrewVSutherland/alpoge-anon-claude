module
public import P.ThetaIntegralModels.KrullDimension.CharZeroIsDomainCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

theorem isNoetherianRingFiniteType : IsDomainFiniteTypeCondition_7 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end Arithmetic.AbelianHeights.SubringCarrier
