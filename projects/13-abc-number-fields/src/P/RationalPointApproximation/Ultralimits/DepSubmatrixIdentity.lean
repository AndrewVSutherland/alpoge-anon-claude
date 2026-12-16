import P.RationalPointApproximation.Ultralimits.DepFrames
import P.AbcPolynomialMethod.PrimitiveElementConstants.SubmatrixIdentity

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero
  mulEqT
  prodGt_11 filterUpwardsExpBound)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def matrixDep_10 (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) : matrixInProof_2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (FamElimInrDepNilData.submatrixIdentity β) * R.J i
  | (_, true) => R.logInProof_17

variable {dep} {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} {Z : matrixInProof_2 dep → submoduleProjectiveVarieties} {y : ι → uniformOnInProof}

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.LocMeasureCondition_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMinCondition R τ y)
include hn hd hτ h

end Arithmetic.G
