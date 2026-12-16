module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.RationalPointSteps.IsRatLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isRatLeDist (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.algebraMapInProof * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P v) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) ≤ δ ∧
        dist y z ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := isRatLeDist_3 w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
