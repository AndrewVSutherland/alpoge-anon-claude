import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

def mvPolynomialInProof_269 (r : ℕ) : MvPolynomial (LtImpl r) ℤ :=
  finrankEqSubmodule r 0 * (finrankEqSubmodule r 2 * X (LtImpl.q 1) + X LtImpl.equivPerm_2 ^ r * finrankEqSubmodule r 1 * X (LtImpl.q 2))
def mvPolynomialInProof_246 (r : ℕ) : MvPolynomial (LtImpl r) ℤ :=
  finrankEqSubmodule r 1 * (finrankEqSubmodule r 2 * X (LtImpl.q 0) - X LtImpl.coeffGt ^ r * finrankEqSubmodule r 0 * X (LtImpl.q 2))

end Arithmetic.A
