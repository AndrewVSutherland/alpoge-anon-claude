import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPolynomialDvdAeval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end Arithmetic.BinaryForms
