module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

noncomputable def corollariesInProof_88 (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def NumberFieldWeierstrassCurveCondition_44 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → LogarithmicRadicalCondition F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W → p.Prime →
      corollariesInProof_88 c γ (finrank ℚ F) κ a < p → ZModMatrixCondition W p

def NumberFieldWeierstrassCurveCondition_50 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → LogarithmicRadicalCondition F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      corollariesInProof_88 c γ (finrank ℚ F) κ a < p → IhCondition W₁ W₂ p → PolynomialKerCondition W₁ W₂

end Corollaries
