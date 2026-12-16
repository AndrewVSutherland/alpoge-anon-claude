module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RedMDifferentiableCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.SupportHouseBound

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem corollariesEqUpperHalfPlane_3 :
    Corollaries.supportHouse_2 = UpperHalfPlane.supportHouse_2 :=
  rfl

theorem corollariesEqUpperHalfPlane_2 :
    Corollaries.upperHalfPlane_2 = UpperHalfPlane.upperHalfPlane_2 :=
  rfl

theorem corollariesEqUpperHalfPlane :
    Corollaries.expLog_4 = UpperHalfPlane.expLog_4 :=
  rfl

theorem redHequiv : RedMDifferentiableCondition := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv hcountImpl
  rw [corollariesEqUpperHalfPlane_3, corollariesEqUpperHalfPlane_2,
    corollariesEqUpperHalfPlane] at *
  exact supportHouseBound_39 red F hF hbdd hk hT hM hequiv hcountImpl

end Corollaries
