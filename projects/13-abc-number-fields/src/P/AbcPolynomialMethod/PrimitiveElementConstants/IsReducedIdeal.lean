import P.AbcPolynomialMethod.PrimitiveElementConstants.WeightDefs
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]
end

def isReducedIdeal {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end Arithmetic.D
