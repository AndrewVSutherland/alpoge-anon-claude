import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree
import P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightMatrix

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem monicConditionInl : FactorialConditionMonicCondition_3 := by
  intro hc l
  have hpc : E.MonicCondition.PrimeInfiniteCondition_3 (E.MonicCondition.isAdicCompleteIdeal_2 + 2) (E.MonicCondition.inlInProof_6 l) l :=
    E.MonicCondition.filterInProof.mulLeMulRightMatrix _ _ _ (E.MonicCondition.filterInProof.outPrime_3 2 3 _ _ _ (E.MonicCondition.filterInProof.arithmeticBoundedDegree 2 4 E.MonicCondition.boundedDegreeMvPolynomial_6 E.MonicCondition.mvPolynomialBound
      (by norm_num [E.MonicCondition.boundedDegreeMvPolynomial_6]) (by norm_num [E.MonicCondition.boundedDegreeMvPolynomial_6, E.MonicCondition.mvPolynomialBound]) l))
  refine hc (E.MonicCondition.isAdicCompleteIdeal_2 + 2) (E.MonicCondition.inlInProof_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end Arithmetic.WittCoordinateVanishing
