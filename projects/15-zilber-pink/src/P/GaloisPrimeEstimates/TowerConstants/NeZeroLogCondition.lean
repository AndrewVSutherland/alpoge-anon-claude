module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def NeZeroLogCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ T → 100 ≤ T → T ^ c ≤ S → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ j → j ≤ n → 1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) β (fun _ => q) (hi * T ^ c) T⁻¹

end ZeroFreeHalfPlane.Field.QuantitativeImpl
