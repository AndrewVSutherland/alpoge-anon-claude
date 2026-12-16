import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

namespace Arithmetic.Parshin.PluricanonicalDegree

theorem arithmeticInProof_220 (h1 : ArithmeticCondition_327) (h2 : ValCondition_11) (h3 : ValCondition_24) (h4 : ArithmeticHyperbolicCondition_2) (h5 : ArithmeticCondition_267) (h6Impl : ArithmeticCondition_215)
    (h7 : ValCondition_13) (h8Impl : ArithmeticCondition_333) (h9Impl : ArithmeticSubmoduleMatrixCondition_11) (h10Impl : ValCondition_26) (h11Impl : ArithmeticSubmoduleMatrixCondition_12) (h12 : ValCondition_19)
    (h13 : ValCondition_7) (depCondition_6 : ValCondition_22) (depInProof_131 : ArithmeticCondition_158) (expInProof_148 : ValCondition_21) (depInProof_132 : ValCondition_14) (memComplSingletonIff_4 : ArithmeticCondition_231)
    (memComplSingletonIff_6 : ValCondition_30) (memComplSingletonIff : ValCondition_16) (h21 : ValCondition_6) (c : FunctionFieldCurves.CardInjectiveSupportMonomialPrimes) (p : NumberFieldPlaceCondition) (v : Val.ModelCondition)
    (n : Val.FiniteDimensionalCharZeroCondition) (q : AbsoluteValueMvPolynomialCondition) : FormInfFinDimData :=
  ⟨h4 c, h5 (h1 c p) (h4 c), h7 c v n, h9Impl v (h4 c) h6Impl (h7 c v n) h8Impl, h11Impl v h6Impl (h7 c v n) (h10Impl v),
    h21 p v (memComplSingletonIff_6 v q (h3 p v (h2 v)) (depInProof_132 v (h4 c)) (memComplSingletonIff_4 p (h1 c p)))
      (memComplSingletonIff v (h1 c p) (h4 c) (depInProof_131 p (h4 c) (h10Impl v) (h12 v (h2 v)) (h13 v) (depCondition_6 v)) (expInProof_148 v))⟩

end Arithmetic.Parshin.PluricanonicalDegree
