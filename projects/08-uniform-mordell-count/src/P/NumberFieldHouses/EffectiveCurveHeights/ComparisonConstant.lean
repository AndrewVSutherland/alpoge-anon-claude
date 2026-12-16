import P.AbcPolynomialMethod.WittCellGeometry.VolumeIdentity

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily

def cVImpl (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def isAdicCompleteIdeal_2 (b : ℕ) : ℝ := cVImpl b * b
def maxInProof_40 (b : ℕ) : ℝ := cVImpl b * (8 * b)
def maxInProof_26 (b : ℕ) : ℝ := 8 * b * cVImpl b
def maxInProof_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxInProof_26 b + |C₀| * (2 + maxInProof_26 b)
def maxInProof_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicCompleteIdeal_2 b + (1 + isAdicCompleteIdeal_2 b) * |C₀| + 10 * b)
def maxInProof_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxInProof_40 b + 2 * |C₀| + 10 * b) + 2
def maxInProof_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxInProof_30 b C₀ + maxInProof_45 b C₀ + 2
def maxInProof_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxInProof_28 b C₀ + 20 * b + maxInProof_26 b + maxInProof_35 b C₀ + 4 * |C₀|
def maxInProof_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxInProof_28 b C₀ + 20 * b + maxInProof_30 b C₀ + maxInProof_35 b C₀
def maxInProof_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxInProof_22 b (coeffEqF b)) (maxInProof_37 b (coeffEqF b))) (maxInProof_28 b (coeffEqF b))) (maxInProof_30 b (coeffEqF b))

def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxInProof_15 b * k + 1)))

def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.E.ConstantFamily
