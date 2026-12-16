import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules (sig)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

namespace SigCoeffMonomialMulTheory

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def algebraMapIdentity : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.coeffGt ^ r * aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r),
    aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.equivPerm_2 ^ r * aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r)]

end SigCoeffMonomialMulTheory
open SigCoeffMonomialMulTheory

end Arithmetic.A
