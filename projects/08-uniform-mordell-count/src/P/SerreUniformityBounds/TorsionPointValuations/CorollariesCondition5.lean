module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def NumberFieldHeightOneSpectrum_88 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, icoXRep (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def CharZeroConstantCoeffCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → PowerSeriesCoeffCondition (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      PowerSeriesCoeffCondition (j₀ : K) u⁻¹ ψ

def CorollariesCondition_288 : Prop :=
  PolynomialNatDegreeCondition_14 → WeierstrassCurveVariableChange → NumberFieldWeierstrassCurveCondition_71 → NumberFieldHeightOneSpectrum_20 → CharZeroWeierstrassCurveCondition_2 →
    CharZeroWeierstrassCurveCondition → NumberFieldHeightOneSpectrum_88 → CharZeroConstantCoeffCondition → NumberFieldHeightOneSpectrum_26

end Corollaries
