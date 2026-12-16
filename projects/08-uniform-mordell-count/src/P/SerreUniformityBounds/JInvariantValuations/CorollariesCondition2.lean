module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def NumberFieldWeierstrassCurveCondition_38 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → corollariesInProof_4 ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, ValuationAlgebraMapCondition_3 W p T w) →
      ht (jInv W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (vAdd w (algebraMap F L (jInv W * (jInv W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv W) / 5000 + log p ^ 3

def NumberFieldWeierstrassCurveCondition_113 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    corollariesInProof_38 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ ZModMatrixCondition W p →
      heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2

def CorollariesCondition_613 : Prop :=
  FInProof_2 → PrimeSubgroupCondition → PrimeSubgroupCondition_3 → NumberFieldWeierstrassCurveCondition_38 → NumberFieldIsGaloisCondition_12 →
    NumberFieldWeierstrassCurveCondition → NumberFieldWeierstrassCurveCondition_27 → NumberFieldWeierstrassCurveCondition_42 → NumberFieldWeierstrassCurveCondition_7 → NumberFieldWeierstrassCurveCondition_113 →
      NumberFieldWeierstrassCurveCondition_103

end Corollaries
