module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def NeZeroAlgebraMapCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l : ℝ) (Y q : ℕ) [NeZero q],
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Real.log S ≤ Ls → Real.log G ≤ Ls →
    ω.LowStepFtopData (l ^ c) (Real.exp Ls) → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ → 100 * Ls ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → Real.log q ≤ Ls →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) β (fun _ => q) (l * Ls ^ c) (200 / S)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
