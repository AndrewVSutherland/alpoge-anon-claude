import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic2
import P.NumberFieldHouses.BinaryFormHouses.HbackMulIdentity
import P.NumberFieldHouses.BinaryFormHouses.PolynomialIdentitySupport
import P.NumberFieldHouses.BinaryFormHouses.PolynomialCoeff
import P.NumberFieldHouses.BinaryFormHouses.HcoefAlgebraMap
import P.NumberFieldHouses.BinaryFormHouses.HBHcoef

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.BinaryForms

theorem hcoefMvPolynomial : NumberFieldMvPolynomialCondition_81 := by
  intro F _ _ q j G B hq hG hsq h01Impl hB hcoefImpl
  have hsizeInProof_3 : mvPolynomialInProof_46 j G = mvPolynomialDvdAeval (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmapImpl, -⟩ := arithmeticInProof_47 (𝓞 F) (j : 𝓞 F) G
  have hSqrtEqSqrtNonneg : Squarefree (map (algebraMap (𝓞 F) F) (mvPolynomialInProof_46 j G)) := by
    rw [hsizeInProof_3, hmapImpl, map_natCast]
    exact hbackMulIdentity arithmeticInProof_47 F _ _ hsq
  exact hBHcoef polynomialIdentitySupport polynomialCoeff_2 hcoefAlgebraMap F q (mvPolynomialInProof_46 j G) B hq (hhom q hG) hSqrtEqSqrtNonneg h01Impl hB hcoefImpl

end Arithmetic.AllDegreesForm.BinaryForms
