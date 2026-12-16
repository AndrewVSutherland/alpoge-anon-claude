module

public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section

namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

open ArithmeticProofFramework RadialMetricAction

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distLeAdd_48 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : radius x₁ ≤ s + ε)
    (h₂ : radius x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ conePairing Φ x₁) (h₂' : s ^ 2 - ε ≤ conePairing Φ x₂)
    (hR : conePairing R (x₁ ⊞₂ x₂) ≤ radius (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := matrixBound Φ x₁ x₂
  have hl : conePairing (x₁ ⊞₂ x₂) Φ - conePairing (x₁ ⊞₂ x₂) R ≤ radius (x₁ ⊞₂ x₂) * dist Φ R := matrixLeDist _ _ _
  rw [matrixIdentity (x₁ ⊞₂ x₂) Φ, matrixIdentity (x₁ ⊞₂ x₂) R] at hl
  have hn := valueNonneg (x₁ ⊞₂ x₂)
  have hn₁ := valueNonneg x₁
  have hn₂ := valueNonneg x₂
  have key : 2 * (s ^ 2 - ε) ≤ radius (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (radius x₁ ^ 2 + radius x₂ ^ 2) - radius (x₁ ⊞₂ x₂) ^ 2 := by
    rw [integrableOnEqIoi, powEqMatrix]; ring
  have hsq : radius x₁ ^ 2 + radius x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with constantZeroNumberField | constantZeroNumberField
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have hk2Impl : (2 * (s ^ 2 - ε)) ^ 2 ≤ (radius (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have aevalEqEvalEval : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ radius (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          radius (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
