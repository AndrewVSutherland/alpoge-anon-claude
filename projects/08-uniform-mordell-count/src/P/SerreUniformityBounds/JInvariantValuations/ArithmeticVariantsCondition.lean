module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IsDedekindDomain NumberField
open scoped Classical

def NumberFieldWeierstrassCurveCondition_135 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : Corollaries.AlgebraMapCarrier W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      pointsAlgebraicClosure W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ vAdd w (jInv W) → 3 ∣ vAdd w W.Δ

def ArithmeticVariantsCondition_91 : Prop := FInProof_2 → WeierstrassCurveVariableChange → NumberFieldWeierstrassCurveCondition_135

def ArithmeticVariantsCondition_93 : Prop :=
  NumberFieldWeierstrassCurveCondition_135 → NumberFieldWeierstrassCurveCondition_110 → PrimeMatrixCondition_14 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 →
    NumberFieldIdealSheafDataCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_64

end Arithmetic.Variants.ModularFormHeights
