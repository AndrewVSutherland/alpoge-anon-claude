module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open ArtinLSeries.BoxShearEstimates

variable {σ : Type}

def matrixInProof_291 (P : σ → MatrixInProof) : σ ⊕ σ → MatrixInProof :=
  Sum.elim (matrixInProof_119 2 (matrixInProof_131 (1 / 2) P)) (matrixInProof_119 2 (matrixInProof_194 (1 / 2) P))

def matrixInProof_374 (h₀ : ℕ) (P : σ → MatrixInProof) : σ × Fin (2 ^ h₀) → MatrixInProof := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def matrixInProof_171 (h₀ : ℕ) (P : σ → MatrixInProof) : σ × Fin (2 ^ h₀) → MatrixInProof := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData
