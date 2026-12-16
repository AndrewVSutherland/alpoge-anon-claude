module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.TowerConstants.AddBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
namespace DivLeDivIffOfPosRightPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monoInProof_4 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end DivLeDivIffOfPosRightPrimesTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
