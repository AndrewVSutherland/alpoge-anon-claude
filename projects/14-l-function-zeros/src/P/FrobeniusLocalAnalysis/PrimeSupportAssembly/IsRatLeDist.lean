module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.RationalPointApproximation.PlaceApproximation.IsRatLeDist

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

theorem isRatLeDist_7 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {y z quantitativeInProof_31 quantitativeInProof_32 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : IsPolarToInvariants (quantitativeInProof_31 ⊞₂ quantitativeInProof_32))
    (hd₁ : dist y quantitativeInProof_31 ≤ ε₁) (hd₂ : dist z quantitativeInProof_32 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.algebraMapInProof * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.algebraMapInProof * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      radius (polynomialIff u) ≤ δ ∧ dist u (quantitativeInProof_31 ⊞₂ quantitativeInProof_32) ≤ 4 * (w.algebraMapInProof + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact isRatLeDist_8 w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end IsGaloisScTheory

end ArtinLSeries
