module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)

def coneSubmoduleZMod (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.lNeCard S n b fun ω α => submoduleZMod_3 E i j (s : ZMod (p ^ n)) α ω

def onePoint_5 (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def matrixCard_3 (matrixInProof_20 T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + k ^ 2 * binEntropyBound (8 * card * τ) (3 * T ^ 2))

end ZeroFreeHalfPlane
