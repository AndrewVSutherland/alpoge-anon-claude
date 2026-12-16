module

public import P.PrimeDigitModels.DigitModelConstruction.MeasureIdentity
import P.PrimeDigitModels.DigitModelConstruction.MassSucc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem PrimeDigitModel.spanGtIndicatorIdentity (D : PrimeDigitModel W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) :
    IntegrableDoubleFactorialCondition (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) :=
  D.massSucc hγ hE hp
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
