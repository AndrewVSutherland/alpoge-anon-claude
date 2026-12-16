module
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeEqPolynomial
public import P.EllipticGaloisImages.ModularPolynomials.DegreeOfEqMvPolynomial2

@[expose] public section

namespace Corollaries

theorem modularFormInProof_3 : IdealHasSumCondition_2 := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.natDegreeEqPolynomial_2 I hN hf hc he

theorem modularFormInProof_4 : IdealEquivCondition := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.natDegreeEqPolynomial_5 I hN hF hc he k

theorem modularFormInProof_7 : IdealHasSumCondition := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.degreeOfEqMvPolynomial_2 I hN hτ hσ hc he

end Corollaries
