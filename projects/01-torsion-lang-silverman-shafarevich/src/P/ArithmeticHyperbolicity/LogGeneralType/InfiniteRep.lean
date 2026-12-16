import P.ArithmeticHyperbolicity.PluriformHeightBounds.Arithmetic
import P.ArithmeticHyperbolicity.AnalyticStepProofs.IntegralFilter
import P.ArithmeticHyperbolicity.LogGeneralType.CharZeroIntermediateFieldCondition
import P.ArithmeticHyperbolicity.LogGeneralType.IdealIsPrime
import P.ArithmeticHyperbolicity.LogGeneralType.RepNonzeroIdeal

namespace Arithmetic.Hyperbolic

theorem integralFilter_6 : CharZeroMvPolynomialCondition_64 :=
  subsetFiniteEmpty BombieriLang.arithmeticInProof_205 infiniteRep integralFilter_3

theorem hyperbolicFinite : HyperbolicFinite := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact integralFilter_6 k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem integralFilter_7 : CharZeroMvPolynomialCondition_54 :=
  subsetFiniteEmpty_2 BombieriLang.arithmeticInProof_205 infiniteRep integralFilter

theorem infiniteRep_2 : CharZeroIntermediateFieldCondition_56 := componentMvPolynomial BombieriLang.arithmeticInProof_210 infiniteRep

end Arithmetic.Hyperbolic
