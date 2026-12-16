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

def NeZeroLogCondition : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    UltrafilterFilterAtTopUniformOnData ω S G → 100 ≤ T → T ^ c ≤ S → ω.ValFrameCondition Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end ZeroFreeHalfPlane
