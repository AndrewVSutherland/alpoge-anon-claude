import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubfieldIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.DepOut
import P.AbcPolynomialMethod.NullSpaceVanishing.DepOut2
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubfield2

namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

theorem constantTuple : ArithmeticAllDegreesFormCondition := depSubfield_3 DepMapCoeffTheory.depSubfieldIdentity DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut
  fun d n M p _ hp => ConstantTuple.qEqZero_4 d n M p hp _

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem minGt_2 : PrimeDepCondition_8 fun d n M => min (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (ConstantTuple.arithmeticConstantTuple_2 d n M) := by
  refine depSubfield_3 DepMapCoeffTheory.depSubfieldIdentity DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut fun d n M p _ => ?_
  rcases le_total (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (ConstantTuple.arithmeticConstantTuple_2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittCoordinateVanishing.arithmeticInProof_132 d n M p hp _ θ Q hθ
      (depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple.qEqZero_4 d n M p hp _

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
