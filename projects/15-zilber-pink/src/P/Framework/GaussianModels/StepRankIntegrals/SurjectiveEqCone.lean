module
public import P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import P.Framework.GaussianModels.StepRankIntegrals.IntCastSurjectiveAct
import P.Framework.GaussianModels.StepRankIntegrals.AppEqRel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem PowerInvariantGaussianModel.LocalImpl.surjectiveEqCone {Z : PowerInvariantGaussianModel} (P : Nat.Primes) (D : Z.LocalImpl P) :
    Nonempty (NumberFieldFinrankCondition Z.massRep D.grpOverPrimes_2 (AlgebraicClosureZMod P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.zMod_81
  exact r.appEqRel

end ArithmeticProofFramework
