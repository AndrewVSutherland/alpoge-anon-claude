module
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldLogIdealCondition
public import P.EllipticGaloisImages.WithoutComplexMultiplication.DivLtDivIff

@[expose] public section

namespace Corollaries

theorem corollariesInProof_124 : NumberFieldLogarithmicRadical :=
  fun _ _ _ _ _ _ hj0 hj1 h6Impl hn hM => NumberFieldWeierstrassCurveCondition.logarithmicRadicalLeLog hj0 hj1 h6Impl hn hM

theorem logBound_180 : NumberFieldLogIdealCondition :=
  fun _ _ _ _ _ habc hκ _ _ _ _ hj0 hj1 h6Impl hn hM hE hθ =>
    NumberFieldWeierstrassCurveCondition.logBound_323 habc hκ hj0 hj1 h6Impl hn hM hE hθ

end Corollaries
