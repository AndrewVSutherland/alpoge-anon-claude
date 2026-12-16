import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

abbrev arithmeticInProof_2 (r m : ℕ) : LtImpl r → ℕ := fun _ => m + 1

end Arithmetic.A
