module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

def artinLSeries_15 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in windowRange p, ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N ω j μ : ℝ) * matrixZMod r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂logMeasure p

def coneGam_3 (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : FinSignTypeAttributeData r :=
  fun i => ZeroFreeHalfPlane.Cone.coneInProof_2 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • gam U)

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
