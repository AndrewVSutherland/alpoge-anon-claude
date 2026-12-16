import P.NumberFieldHouses.IntegralPointsAllDegrees.RangeArithmeticCondition

namespace Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory

def factorialInProof_39 (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def arithmeticVariants_35 (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def factorialInProof_143 (a N : ℕ) : ℕ := 16 * (factorialInProof_39 a N + 1) * (a * N + N + 2) ^ 4

def arithmeticVariants_22 (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def arithmeticVariants_9 (a N : ℕ) : ℕ := 2 * arithmeticVariants_35 a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + arithmeticVariants_35 a N + 3)

def factorialInProof_8 (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (factorialInProof_39 a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def factorialInProof_76 (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * factorialInProof_39 a N * (N + 1))

def factorialInProof_183 (a N : ℕ) : ℕ := arithmeticVariants_9 a N + factorialInProof_8 a N

def allDegreesFormRange (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  AllDegreesForm.rangeInProof_3 factorialInProof_143 arithmeticVariants_22 factorialInProof_183 factorialInProof_76 B a N

def expFactorialFactorial (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * allDegreesFormRange B a N * (allDegreesFormRange B a N).factorial

def allDegreesFormRange_2 (B : ℕ → ℕ) (δ : ℕ) : ℕ := AllDegreesForm.rangeInProof_9 (allDegreesFormRange B) δ

end Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory
