module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def TendstoFinsetSumCondition.expInProof_11 (g : TendstoFinsetSumCondition) (L : ℕ) : ℝ := Real.exp (L * g.η)

def TendstoFinsetSumCondition.expInProof_8 (g : TendstoFinsetSumCondition) (L : ℕ) : ℝ := g.β * g.expInProof_11 L

end ZeroFreeHalfPlane
