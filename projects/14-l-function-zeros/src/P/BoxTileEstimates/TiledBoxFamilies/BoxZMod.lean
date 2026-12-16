module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ}

def artinLSeries_24 (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def artinLSeries_32 (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def boxInProof_14 (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.mvPolynomialDvdAeval u (zMod_2 b z) α - (((e.mvPolynomialDvdAeval u z α).val : ℕ) : ZMod (Q α))

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
