import P.NumberFieldHouses.IdealNormBounds.BlockSize

section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)
end Arithmetic
