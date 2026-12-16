module
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

theorem cutOutInWeightGtSubmodule (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (θ : ℝ≥0) {E E' : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E E')) :
    ResidueGeometry.aevalEqRange W θ (spanRange S n a E ⊞₂ spanRange S n c E') =
      spanRange S n (fun i μ => a i μ - θ) E ⊞₂ spanRange S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [MeasurableConstEqvTheory.spanRangeEqZero_2, boxEqTop]
    exact MeasurableConstEqvTheory.valueEqZero_260 S θ
  | succ j => exact MeasurableConstEqvTheory.spanRangeIdentity_16 S ha hc θ hE

end ZeroFreeHalfPlane.Cone
