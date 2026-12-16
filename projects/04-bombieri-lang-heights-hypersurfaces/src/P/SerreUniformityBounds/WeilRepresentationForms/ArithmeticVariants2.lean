module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants3
public import P.SerreUniformityBounds.WeilRepresentationForms.OfFiniteIdeal
public import P.SerreUniformityBounds.WeilRepresentationForms.ToFunMapOne
public import P.SerreUniformityBounds.WeilRepresentationForms.HfinCompRange
public import P.SerreUniformityBounds.WeilRepresentationForms.ModularForm
public import P.SerreUniformityBounds.WeilRepresentationForms.ModularForm3
public import P.SerreUniformityBounds.WeilRepresentationForms.QExpansion
public import P.SerreUniformityBounds.WeilRepresentationForms.ElimWit

@[expose] public section

namespace Corollaries

theorem arithmeticVariants_7 : ModularFormGammaCondition :=
  Arithmetic.Variants.ModularFormHeights.hspanHstab Arithmetic.Variants.ModularFormHeights.ofFiniteIdeal Arithmetic.Variants.ModularFormHeights.hspanGamma
    (Arithmetic.Variants.ModularFormHeights.hfinCompRange Arithmetic.Variants.ModularFormHeights.oneMemStrictPeriodsSL
      Arithmetic.Variants.ModularFormHeights.subalgebraAdjoinRangeEqRangeAeval)
    (Arithmetic.Variants.ModularFormHeights.hcoeffMvPolynomial Arithmetic.Variants.ModularFormHeights.elimWit)

end Corollaries
