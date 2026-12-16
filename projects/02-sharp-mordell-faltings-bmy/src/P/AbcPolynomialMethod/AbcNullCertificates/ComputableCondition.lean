import P.AbcPolynomialMethod.AbcNullCertificates.MonicConditionCondition
import P.AbcPolynomialMethod.AbcNullCertificates.AddEqMax

namespace Arithmetic.E.MonicCondition

theorem submoduleInl_2 (h1 : LiftCountCondition) (h2 : ArithmeticMonicConditionCondition_3) (h3 : ArithmeticMonicConditionCondition_2) (h4 : FactorialConditionMonicCondition_2) (h5 : MonicConditionCondition_2) :
    MvPolynomialMonicCondition submoduleInProof_50 inlInProof_6 inlInProof_18 := by
  intro l
  have hc : ArithmeticMonicConditionCondition_4 2 4 isAdicCompleteIdeal_2 (inlInProof_6 l) l := h1 2 4 boundedDegreeMvPolynomial_6 mvPolynomialBound (by norm_num [boundedDegreeMvPolynomial_6]) (by norm_num [boundedDegreeMvPolynomial_6, mvPolynomialBound]) l
  exact h5 (isAdicCompleteIdeal_2 + 2) (inlInProof_6 l) l _ (h3 isAdicCompleteIdeal_2 (inlInProof_6 l) l (h2 2 3 isAdicCompleteIdeal_2 (inlInProof_6 l) l hc)) (h4 _ _)

theorem computableCondition_22 (h1 : LiftCountCondition) (h2 : ArithmeticMonicConditionCondition_3) (h3 : ArithmeticMonicConditionCondition_2) (h4 : FactorialConditionMonicCondition_2) (h5 : MonicConditionCondition_2) : ComputableCondition_25 :=
  ⟨submoduleInProof_50, inlInProof_6, inlInProof_18, computableInProof_14, computableInProof_11, submoduleInl_2 h1 h2 h3 h4 h5⟩

end Arithmetic.E.MonicCondition
