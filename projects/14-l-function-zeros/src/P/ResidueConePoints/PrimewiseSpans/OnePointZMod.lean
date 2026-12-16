module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

def artinLSeries_2 (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def matrixZModToNNReal (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b j μ

def onePointZMod_34 {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end ArtinLSeries.GaloisConjugateShifts
