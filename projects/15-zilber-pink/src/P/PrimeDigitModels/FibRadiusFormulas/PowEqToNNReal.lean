module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition
public import P.PrimeDigitModels.StableGLModPrimePower.Shift
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds
public import P.PrimeDigitModels.FibRadiusFormulas.SetoidIdentity
public import P.PrimeDigitModels.FibRadiusFormulas.PowEqToNNReal2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem powEqToNNReal (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsBoundedWeight p (d v)) (hc : ∀ v, IsBoundedWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B (d v) v ⊞₂ OnePointMeasurableRealToNNRealTheory.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        radius (fibZMod p N y s) ^ 2 :=
  OnePointConeTheory_2.powEqToNNReal_2 B N d c hd hc hy s

end ZeroFreeHalfPlane.Cone
