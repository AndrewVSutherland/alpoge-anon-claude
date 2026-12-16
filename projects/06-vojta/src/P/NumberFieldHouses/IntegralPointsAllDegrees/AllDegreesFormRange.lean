import P.NumberFieldHouses.IntegralPointsAllDegrees.RangeArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.Factorial

namespace Arithmetic.AllDegreesForm
open Arithmetic.D

def arithmeticInProof_33 (a N : ℕ) : ℕ := (factorialInProof_14 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def arithmeticAbelianHeights_9 (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def arithmeticVariants_9 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def factorialInProof_8 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def arithmeticInProof_26 (a N : ℕ) : ℕ := arithmeticVariants_9 a N + factorialInProof_8 a N
def factorialInProof_76 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def allDegreesFormRange (B : ℕ → ℕ) (a N : ℕ) : ℕ := rangeInProof_3 arithmeticInProof_33 arithmeticAbelianHeights_9 arithmeticInProof_26 factorialInProof_76 B a N

end Arithmetic.AllDegreesForm
