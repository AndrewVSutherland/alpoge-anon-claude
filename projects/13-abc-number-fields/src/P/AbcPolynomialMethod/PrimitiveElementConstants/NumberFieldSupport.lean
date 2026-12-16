import P.AbcPolynomialMethod.PrimitiveElementConstants.IsReducedIdeal
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

namespace Arithmetic.AdjoinRootSupportTheory
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def hPImpl (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end

end Arithmetic.AdjoinRootSupportTheory
