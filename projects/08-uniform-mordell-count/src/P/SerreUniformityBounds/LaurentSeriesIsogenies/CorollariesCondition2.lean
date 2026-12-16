module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

def CharZeroToAffineCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def CharZeroToAffineCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def CharZeroToAffineCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def CorollariesCondition_348 : Prop :=
  CharZeroToAffineCondition → CharZeroToAffineCondition_2 → CharZeroToAffineCondition_4 → CharZeroToAffineCondition_7

def CorollariesCondition_460 : Prop :=
  CharZeroWeierstrassCurveCondition_3 → CharZeroToAffineCondition_7 → CharZeroToAffineCondition_3

def CorollariesCondition_360 : Prop := WeierstrassCurvePeriodPairCondition_2 → CharZeroToAffineCondition_2

end Corollaries
