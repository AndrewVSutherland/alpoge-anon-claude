module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def mvPolynomialInProof_108 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end Arithmetic.Roth
