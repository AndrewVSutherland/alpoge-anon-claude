import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace ArithmeticCondition_166

variable {F : Type} [Field F] [NumberField F]

theorem intValuationLeMax (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem maxIdentity_37 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (intValuationLeMax v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := intValuationLeMax v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end ArithmeticCondition_166

open ArithmeticCondition_166 in
theorem unfoldMaxIdentity : ArithmeticCondition_166 := by
  intro hS F _ _ q G j x y
  have hvalImpl := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold heightOneSpectrumIntValuation
  simp only [hvalImpl, maxIdentity_37]

end Arithmetic.BinaryForms
