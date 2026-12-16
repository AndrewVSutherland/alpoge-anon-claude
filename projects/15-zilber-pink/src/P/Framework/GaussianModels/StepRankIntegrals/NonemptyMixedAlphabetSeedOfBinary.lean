module

public import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtDist
import P.Framework.GaussianModels.StepRankIntegrals.LimValid

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem GaussianSeedModel.nonempty_mixedAlphabetSeed_of_binary (m : GaussianSeedModel BinaryIndex) : Nonempty (GaussianSeedModel MixedAlphabetIndex) :=
  open CongrDistLimUnderTheory in
  ⟨⟨m.M, m.mass, limUnderAtTop_4 m, moveEqStep_2 m, hxLaw m, tendstoNhdsUniqueHxEq m, stepPull m,
    limUnderAtTop_5 ∘ m.Δ, limPrimeGt m⟩⟩
end ArithmeticProofFramework
