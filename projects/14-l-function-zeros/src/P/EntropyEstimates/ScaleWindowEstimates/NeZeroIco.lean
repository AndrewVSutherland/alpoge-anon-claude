module

public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

abbrev matrixInProof_2 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev CoeffEvalCondition {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (matrixInProof_2 κ m → ZMod N)

def matrixInProof_47 {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) : CoeffEvalCondition 𝓔 N → matrixInProof_2 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def MvPolynomialIsHomogeneousCondition {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : FamImpl w (CoeffEvalCondition 𝓔 N) :=
  famInProof_3 ϖ R fun v => famInProof m v (matrixInProof_47 𝓔 N)

def mulNotMemNonunits {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : FamImpl w (CoeffEvalCondition 𝓔 N) :=
  FamilyOperations.univCard (5 * m) (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R)

def icoIndicator_2 (g : TendstoFinsetSumCondition) {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.tendstoGtElimDistinct i).indicator 1 μ else 0

def zMod_15 {κ m : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {N N₁ : ℕ} (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁) :
    CoeffEvalCondition 𝓔 N :=
  (x.1, zMod_2 x.2 D)

end ArtinLSeries.Filter
