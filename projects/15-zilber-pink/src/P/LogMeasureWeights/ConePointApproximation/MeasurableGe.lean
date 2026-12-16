module
public import P.LogMeasureWeights.ConePointApproximation.MeasurePrimeBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem measurableGe (hIooIdentity : MeasurableSet (windowRange p)) {x : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) (j : ℕ) :
    Measurable (ZeroFreeHalfPlane.aevalEqRange p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator hIooIdentity, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl
