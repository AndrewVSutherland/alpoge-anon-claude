module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def MeasurableConditionCardCondition {σ : Type} [Fintype σ] (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ P ∈ ω.S, (∀ α, MeasurableCondition n (a P α)) ∧ ∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S

end ZeroFreeHalfPlane
