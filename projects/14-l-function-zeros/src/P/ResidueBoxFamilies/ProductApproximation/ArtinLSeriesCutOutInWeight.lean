module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition

open Classical

def rangeFilter_13 (η β : ℝ) (r h₀ : ℕ) (x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (x.1 : ℕ) ν k).card

def ArtinLSeriesCutOutInWeightCarrier_2 (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * artinLSeriesCutOutInWeight β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (ArtinLSeriesCutOutInWeightCarrier_2 β r h₀) := by
  unfold ArtinLSeriesCutOutInWeightCarrier_2; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (ArtinLSeriesCutOutInWeightCarrier_2 β r h₀) := by
  unfold ArtinLSeriesCutOutInWeightCarrier_2; infer_instance

abbrev ArtinLSeriesCutOutInWeightCarrier (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × ArtinLSeriesCutOutInWeightCarrier_2 β r h₀

def rangeFilter_12 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : ArtinLSeriesCutOutInWeightCarrier Φ β r h₀) : ℤ → ℕ :=
  rangeFilter_13 η β r h₀ α.2.1

def logbInProof_2 (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def artinLSeriesCutOutInWeight_5 {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : ArtinLSeriesCutOutInWeightCarrier_2 β r h₀) :
    ArtinLSeriesCutOutInWeightCarrier Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end ArtinLSeries.CutOutInWeightImpl.PermCondition
