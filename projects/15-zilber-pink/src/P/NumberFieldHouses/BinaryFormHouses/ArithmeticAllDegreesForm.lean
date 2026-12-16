import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open Arithmetic.AllDegreesForm

theorem arithmeticAllDegreesForm_38 (hE : NumberFieldLogCondition_17) (hR : NumberFieldMvPolynomialCondition_75) (hF : NumberFieldMvPolynomialCondition_60) : NumberFieldMvPolynomialCondition_14 := by
  intro F _ _ q r K G H a b hr hG hH hc hb hvImpl hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hvImpl ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
