module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def minMax (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def maxLam (lam μ : ℝ) : ℝ := max μ 0 / lam

def minMaxMaxLam (t lam μ : ℝ) : ℝ := 2 * minMax t μ - 1 - 2 * maxLam lam μ

def submoduleInProof_92 (H N' : ℕ) : MixedSampleSpace → ℤ := fun o => lieLeNorm (coordVar H 0) o + (H : ℤ) * lieLeNorm (coordVar N' 1) o

def submoduleInProof_95 (N' : ℕ) : MixedSampleSpace → ℤ := fun o => lieLeNorm (coordVar N' 2) o - lieLeNorm (coordVar N' 1) o

def submoduleInProof_156 (H N' : ℕ) : Fin 2 → MixedSampleSpace → ℤ := ![submoduleInProof_92 H N', submoduleInProof_95 N']

end ZeroFreeHalfPlane
