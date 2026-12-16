import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)

end Arithmetic.AdditivePointCondition_2
