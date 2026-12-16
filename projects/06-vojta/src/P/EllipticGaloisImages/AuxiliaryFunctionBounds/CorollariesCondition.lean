module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open NumberField Module IsDedekindDomain

def ValuationSubringIsDivisorial_2 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, CorollariesCondition_2 (W₁.map σ) L₁ ∧ CorollariesCondition_2 (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def NumberFieldWeierstrassCurveCondition_115 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → ValuationSubringIsDivisorial_2 W₁ W₂ σ α → IsAlgebraic ℚ α

def NumberFieldWeierstrassCurveCondition_116 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → ValuationSubringIsDivisorial_2 W₁ W₂ σ α →
      ValuationSubringIsDivisorial_2 W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def ZModCondition_4 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, InjectiveRangeCondition W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, pointsAlgebraicClosure W σ (e v) = e (c • v)

def NumberFieldWeierstrassCurveCondition_48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (jInv W) ≤ 1 → ZModCondition_4 W p →
      p ≤ 144 * finrank ℚ F + 1

def NumberFieldWeierstrassCurveCondition_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → IhCondition W₁ W₂ p → ¬ PeriodPairLatticeCondition_3 W₁ W₂ →
      (PeriodPairLatticeCondition_2 W₁ → ZModMatrixCondition W₁ p) → PeriodPairLatticeCondition_9 W₁ W₂

def CorollariesCondition_320 : Prop :=
  WeierstrassCurvePeriodPairCondition → PeriodPairLatticeCondition → NumberFieldWeierstrassCurveCondition_48 → NumberFieldWeierstrassCurveCondition_35

end Corollaries
