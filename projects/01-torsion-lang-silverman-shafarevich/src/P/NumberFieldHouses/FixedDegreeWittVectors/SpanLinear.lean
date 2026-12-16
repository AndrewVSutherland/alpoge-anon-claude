import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

namespace Arithmetic.FixedDegree

theorem spanLinear (chain : SubmoduleLenCondition_2) (mono : PrimeCharPCondition_54) (wittVectorMatrix : PrimeShiftCondition_2)
    (change : PrimeCharPCondition_5) (weight : PrimeSupportCondition_2) (degree : PrimeCondition_14) (submoduleLeSum : PrimeCondition_17)
    (wittVectorCoeffCondition : PrimeCharPCondition_71) (primeCondition_28 : PrimeCondition_8) (top : PrimeConditionCondition_3) (matrixInProof_75 : PrimeConditionCondition_8)
    (polynomialMvPolynomial_2 : WittVectorCondition_8) (mvPolynomialInProof_4 : WittVectorCondition_7) (inverse : WittVectorCondition_9) (algebraicIndependentGtIdeal : PrimeConditionCondition_9)
    (shift : PrimeConditionCondition_2) (step : PrimeConditionCondition_7) (midCells : PrimeConditionCondition_4) (lLeSubring : PrimeConditionCondition_5) :
    LenConditionCardConditionCondition := by
  intro span linear existsMvPolynomialAeval_3 normal chartImpl polyInProof_3 G hG
  have inv := inverse span
  exact lLeSubring chain span weight wittVectorCoeffCondition primeCondition_28 degree
    (step span existsMvPolynomialAeval_3 weight (top span normal mono weight primeCondition_28)
      (mvPolynomialInProof_4 span linear existsMvPolynomialAeval_3 polyInProof_3 weight (matrixInProof_75 span chartImpl submoduleLeSum weight)
        (polynomialMvPolynomial_2 span linear change))
      (algebraicIndependentGtIdeal span linear change inv))
    (shift span linear wittVectorMatrix weight inv) G (midCells span degree G hG)

end Arithmetic.FixedDegree
