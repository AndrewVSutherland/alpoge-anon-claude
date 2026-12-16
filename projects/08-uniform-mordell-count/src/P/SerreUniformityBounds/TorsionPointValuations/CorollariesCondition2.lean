module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def NumberFieldHeightOneSpectrum_132 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrassCurve_2 j₀ t₀).toAffine.Point)
    (P₀ : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = corollariesInProof_9 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrassCurve_2 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), CorollariesCondition_14 p j₀ u ∧ PowerSeriesCoeffCondition (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (icoXRep (weierstrassCurve_2 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (weierstrassCurve_2 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) ^ μ

def CorollariesCondition_377 : Prop :=
  WeierstrassCurveToAffineCondition → CharZeroWeierstrassCurveCondition_2 → CharZeroWeierstrassCurveCondition → NumberFieldHeightOneSpectrum_26 → NumberFieldHeightOneSpectrum_132

end Corollaries
