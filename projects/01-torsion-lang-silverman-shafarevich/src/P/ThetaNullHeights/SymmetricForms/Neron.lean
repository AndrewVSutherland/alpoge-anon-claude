module
public import P.ThetaNullHeights.SymmetricForms.Neron4
public import P.ThetaNullHeights.SymmetricForms.SizeLeTrans
public import P.ThetaNullHeights.SymmetricForms.DsimpPoint
public import P.ThetaNullHeights.SymmetricForms.OffHmono
public import P.ThetaNullHeights.SymmetricForms.NeIffHaveI

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem neron_5 : LiftCondition_20 :=
  LiftCondition_20.neron sizeLeTrans dsimpPoint offHmono neIffHaveI

end Arithmetic.AbelianHeights.ThetaNullHeight
