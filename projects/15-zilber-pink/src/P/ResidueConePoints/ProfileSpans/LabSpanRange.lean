module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.PrimeDigitModels.DigitModelConstruction.ZModOnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

def coneInProof_2 (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def lNeCard {σ : Type} [Fintype σ] (S : PrimePowerFiltrationSystem D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : MixedSampleSpace → σ → ZMod (p ^ n)) : W.M.F :=
  boxSum Finset.univ fun α => spanRange S n (a α) fun ω => E ω α

def cardEqT (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (b i))

def eNNRealLeMetric (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a i))

def finrankZMod (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (b i))

def labSpanRange (S : PrimePowerFiltrationSystem D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  lab (spanRange S n a) (spanRange S n c) E₁ E₂ v

end ZeroFreeHalfPlane.Cone
