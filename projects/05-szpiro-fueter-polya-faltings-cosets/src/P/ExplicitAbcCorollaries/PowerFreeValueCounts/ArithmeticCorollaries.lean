module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.Corollaries
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HprodHtailRangeFilter

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

theorem arithmeticCorollaries : CastRingHomSeparableCondition_33 := by
  intro f hsep k hk
  rw [Arithmetic.PolynomialAbcCorollaries.tendstoCorollaries Arithmetic.PolynomialAbcCorollaries.unfoldCardProduct
    (Arithmetic.PolynomialAbcCorollaries.leadingCoeffMulNeZero Arithmetic.PolynomialAbcCorollaries.unfoldCardProduct Arithmetic.PolynomialAbcCorollaries.haHb
      Arithmetic.PolynomialAbcCorollaries.hleadLeadingCoeff Arithmetic.PolynomialAbcCorollaries.posUnfold) Arithmetic.PolynomialAbcCorollaries.maxLeMaxRight f hsep k hk]
  exact Corollaries.hrootsInProof_3 f hsep k hk

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
