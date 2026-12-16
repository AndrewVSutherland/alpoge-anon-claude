module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem distBound_132 (z z' : L2Filtration 𝔏) : dist (v.isUnitIffEval z) (v.isUnitIffEval z') ≤ dist z z' :=
  (v.integralIdentityIdentity z z').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one z z')

theorem valueEqZero_226 (n : v.T.toLatticeSystem.X) : v.b (0 : L2Filtration 𝔏) n = 0 := by
  have h := v.distBound_13 0 n
  have hn : radius (0 : L2Filtration 𝔏).shiftByNegFirstMoment = 0 :=
    le_antisymm ((L2Filtration.rBound_2 v.totalRank_eq_one 0).trans (by simp)) (by unfold RadialMetricAction.radius; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end ZeroFreeHalfPlane
