module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

theorem isRatLeDist (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ω.EvalGtNcardCondition δ fun P => dist (A.reduceFiltration P w) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ≤ δ ∧
        dist y z ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P z) + δ := by
  obtain ⟨w, h1, h2, -, h3⟩ := isRatLeDist_3 hA ω hS hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨w, h1, h2, h3⟩

end ZeroFreeHalfPlane
