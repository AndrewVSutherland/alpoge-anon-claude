module

public import P.GaloisReductionEstimates.RationalBoxSums.IsGoodRule

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ExistsSubfieldOnePoint

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (onePointZMod_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def spanUniv_4 (W : ResidueGaussianGeometry p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  boxSum Finset.univ fun α => truncEntropySum W n (E α)

def natDegreeNeEval {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → MixedSampleSpace → R) : MixedSampleSpace → R :=
  fun ω => ∑ α, a α * E α ω

def submoduleZMod_14 {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → ZMod p :=
  natDegreeNeEval (fun α => digitAt p 0 (a α)) fun α => digitAt p i ∘ E α

def lab {n : ℕ} (q y : PrimePowerFiltrationRule W n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (onePointZMod E₁ E₂ s) ⊞₂ y (onePointZMod_2 E₁ E₂ s)

def onePointZMod_13 (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) : W.M.F :=
  (windowDigitFiltration D η l j).up (j + 1) E₁ ⊞₂ (windowDigitFiltration D η l j).up (j + 1) E₂

def indicatorIdentityZMod (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  fibZMod p C (fun v => D.weightedFiltration (γ * (1 - windowIndicator η l)) (onePointZMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v)) s ⊞₂
    fibZMod p C (fun v => D.weightedFiltration (γ * windowIndicator η l) (onePointZMod (digitAt p j ∘ E₁) (digitAt p j ∘ E₂) v)) s

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
