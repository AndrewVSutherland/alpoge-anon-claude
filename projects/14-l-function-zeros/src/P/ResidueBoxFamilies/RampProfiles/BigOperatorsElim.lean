module

public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory

open ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

abbrev ArtinLSeriesCarrier (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def elimInProof_38 {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ → ℤ → ℕ :=
  Sum.elim (artinLSeries_20 f) (fun i => artinLSeries_10 m f i.1)

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory
