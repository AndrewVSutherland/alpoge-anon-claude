import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

namespace Arithmetic.E.DenseGeometryEstimates

def maxInProof_24 (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + maxInProof_2 2000 n + 10
def maxInProof_23 (n : ℕ) : ℕ := 530 + 224 * n
def maxInProof_36 (n : ℕ) : ℕ := 2 * (maxInProof_24 n * maxInProof_23 n) + 10 * (maxInProof_24 n + 30)

open ArithmeticProofFramework in
def MaxLogCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (maxInProof_24 n * maxInProof_23 n) ≤ J → Real.log J ≤ t →
  ScaleRegime.resLog d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 2 (maxInProof_24 n) (maxInProof_24 n * maxInProof_23 n) J t

end Arithmetic.E.DenseGeometryEstimates
