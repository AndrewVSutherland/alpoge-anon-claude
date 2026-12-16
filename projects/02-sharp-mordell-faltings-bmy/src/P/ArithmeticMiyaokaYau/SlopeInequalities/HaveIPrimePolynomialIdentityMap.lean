import P.ArithmeticMiyaokaYau.SlopeInequalities.FrameDimCondition
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.HaveIPrime
import P.ArithmeticMiyaokaYau.GaloisStablePoints.CardMap
import P.ArithmeticMiyaokaYau.SlopeInequalities.Val
import P.ArithmeticMiyaokaYau.SlopeInequalities.SMemEval
import P.ArithmeticMiyaokaYau.SlopeInequalities.AddSubgroup

namespace Arithmetic.Parshin.PluricanonicalDegree

theorem haveIPrimePolynomialIdentityMap (c : FunctionFieldCurves.CardInjectiveSupportMonomialPrimes) (v : Val.ModelCondition) (d : IntermediateFieldAdjoinCondition_3) : OddMvPolynomialCondition_2 → NumberFieldFinrankCondition_100 :=
  have p := haveIPrime
  have m := cardMap p
  have k := valInProof_11 c p v v.polynomialIdentity_7 m.pole
  have r := coeffInProof_12 c p
  castCore p (polynomialIdentityZeroAdd (hbInProof p m.split (cardImage d)) m.evalEqZero_6 m.coords) k.form
    (elimExtendHeight p m k.form (branchInj p) (infLog_2 p k (hpreimageSubHbound c k.eq)) (rangeSumNonneg p m (patchPlain p v k.form
      (valCondition_8 v m.pole (valCondition_12 p v (valCondition_11 v)) (valCondition_13 v k.form) (rationalPointHi p r))
      (factorialInProof_131 p k.form (valCondition_14 v) (valCondition_7 v (valCondition_11 v)) (valCondition_2 v) (valCondition_10 v))
      (submonoidOneBound v r k.form (valCondition_9 v)))) (maxPlain p (finitePlaceLog_4 p)))

end Arithmetic.Parshin.PluricanonicalDegree
