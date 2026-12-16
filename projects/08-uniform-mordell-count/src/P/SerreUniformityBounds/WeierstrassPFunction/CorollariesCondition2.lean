module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def ToAffinePointCondition_6 : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (weierstrassCurveLaurentSeries ℂ j₀).toAffine.Point)
    (x₁ toAffinePoint_54 : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) → ConstantCoeffIcoXRepCondition p j₀ T φ →
      PowerSeriesCoeffCondition (j₀ : ℂ) (coeff 1 φ) φ

def CharZeroCountableCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def CorollariesCondition_132 : Prop :=
  CharZeroCountableCondition → ToAffinePointCondition_6 → CharZeroToAffineCondition_5

def ToAffinePointCondition : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrassCurveLaurentSeries ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 f)

def ToAffinePointCondition_2 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrassCurveLaurentSeries ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (weierstrassCurve_2 j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 F) = icoXRep (weierstrassCurveLaurentSeries ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) =
          jInv (weierstrassCurveLaurentSeries ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, jInv (weierstrassCurve_2 j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = icoXRep (weierstrassCurve_2 j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def WeierstrassCurveToAffineCondition_5 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (weierstrassCurve_2 j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = corollariesInProof_9 j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ modularFormUpperHalfPlane τ₀ = j₀ ∧ corollariesInProof_18 a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), modularFormUpperHalfPlane (τ t) = jInv (weierstrassCurve_2 j₀ t) ∧
          modularFormUpperHalfPlane (corollariesInProof_18 a b c d (τ t)) = icoXRep (weierstrassCurve_2 j₀ t) p (S t)

def ExpAnalyticAtCondition : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    modularFormUpperHalfPlane τ₀ = j₀ → 0 < a * d - b * c → corollariesInProof_18 a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ) = j₀ + ψ (modularFormUpperHalfPlane τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, modularFormUpperHalfPlane τ ≠ j₀

def AnalyticAtPowerSeriesCondition : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, powerSeries_3 F - C j₀ -
        Polynomial.aeval (powerSeries_3 G - C j₀) (trunc μ φ) = (powerSeries_3 G - C j₀) ^ μ * g) →
      φ = powerSeries_3 ψ

def CorollariesCondition_392 : Prop :=
  ToAffinePointCondition → ToAffinePointCondition_2 → WeierstrassCurveToAffineCondition_5 → ExpAnalyticAtCondition →
    AnalyticAtPowerSeriesCondition → AnalyticAtDerivCondition_3 → AnalyticAtDerivCondition →
      ToAffinePointCondition_6

def PeriodPairLatticeCondition_18 : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def CorollariesCondition_437 : Prop :=
  WeierstrassCurvePeriodPairCondition_2 → PeriodPairModularFormCondition → WeierstrassCurvePrimeCondition_4 → PeriodPairLatticeCondition_18 →
    WeierstrassCurveToAffineCondition_5

end Corollaries

