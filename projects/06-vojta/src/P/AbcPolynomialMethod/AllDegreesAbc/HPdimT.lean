import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open Arithmetic.E.ConstantHAbcStatementCondition (PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5 PrimeWittVectorCondition_7)

theorem hPdimT_2 (hH : PrimeSubmoduleCondition) (hΦ : PrimeRestrictSupportCondition) (hB : PrimeWittVectorCondition_5) (hW : PrimeWittVectorCondition_7) (hRP : PrimeMvPolynomialCondition_24) (nhdsInProof : PrimeMvPolynomialCondition_25)
    (hRT : ArithmeticAllDegreesFormCondition_57) (hPdimT : PrimeMvPolynomialCondition_21) (argumentInProof_77 : PrimeMvPolynomialCondition_23) (hN : ArithmeticAllDegreesFormCondition_59) (hC : ArithmeticAllDegreesFormCondition_52) (hSc : PrimeSubfieldCondition_25)
    (hOne : PrimeSubfieldCondition_21) (argumentInProof_22 : PrimeSubfieldCondition_26) (hE : ArithmeticAllDegreesFormCondition_14) (eReal_11 : ArithmeticAllDegreesFormCondition_13) : CardMvPolynomialCondition_4 :=
  eReal_11 (hC hH hΦ (hRT hH hΦ hB hW hRP nhdsInProof) hPdimT argumentInProof_77 hN) (hE hH hΦ hSc hOne argumentInProof_22)

end Arithmetic.AllDegreesForm.WeightedHomogenization
