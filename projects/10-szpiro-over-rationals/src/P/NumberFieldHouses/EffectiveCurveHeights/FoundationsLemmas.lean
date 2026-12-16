import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentityMvPolynomial
import P.NumberFieldHouses.EffectiveCurveHeights.Factorial
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapSubmatrix
import P.NumberFieldHouses.EffectiveCurveHeights.RangeCoeff
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic4
import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticAbelianHeights
import P.NumberFieldHouses.EffectiveCurveHeights.AddBoundMaxBound
import P.NumberFieldHouses.EffectiveCurveHeights.EvalRingHom

namespace Arithmetic.D

theorem h1H3 {cm isAdicCompleteIdeal cg ci : ℕ → ℕ → ℕ → ℕ} (hm : NumberFieldFinrankCondition_132 cm) (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal)
    (hg : NumberFieldFinrankCondition_82 → MvPolynomialMonicCondition_3 → NumberFieldFinrankCondition_35 factorialInProof_14 → NumberFieldFinrankCondition_160 cg) (hi : NumberFieldFinrankCondition_113 ci) :
    NumberFieldFinrankCondition_56 (arithmeticInProof_8 (arithmeticInProof_44 cm isAdicCompleteIdeal) (arithmeticInProof_26 cg ci) (arithmeticAbelianHeights_9 factorialInProof_14)) :=
  h1H3_2 (hm := hm) (hq := hq) (hr := normIdentityMvPolynomial) (hs := factorialInProof_106)
    (h1Impl := fun hm hq => lamLogNonneg hm hq) (h2 := algebraMapSubmatrix) (hk := primePrime)
    (hg := hg) (hw := natDegreeNatDegreeMul) (hi := fun _ _ _ _ _ => hi)
    (h3Impl := fun hg hi => hstrictPullbackRangeConst hg hi) (h4 := addBoundMaxBound _ _ _)
    (h5' := fun hr hs => rangeConstDerivative hr hs)

end Arithmetic.D
