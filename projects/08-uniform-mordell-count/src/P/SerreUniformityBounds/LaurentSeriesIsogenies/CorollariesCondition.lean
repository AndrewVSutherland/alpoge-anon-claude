module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3
public import P.SerreUniformityBounds.TorsionPointValuations.LiftCondition2

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev weierstrassCurveLaurentSeries (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def ConstantCoeffIcoXRepCondition {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    icoXRep (weierstrassCurveLaurentSeries K j₀) p T - j₀ -
        Polynomial.aeval (jInv (weierstrassCurveLaurentSeries K j₀) - j₀) (trunc μ φ) =
      (jInv (weierstrassCurveLaurentSeries K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def CharZeroWeierstrassCurveCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrassCurve_4 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def CharZeroToAffineCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def CharZeroToAffineCondition_8 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) →
      icoXRep (weierstrassCurve_2 j₀ (0 : K)) p T₀ = j₀

def CorollariesCondition_431 : Prop := CharZeroWeierstrassCurveCondition_3 → CharZeroToAffineCondition_8

def CharZeroToAffineCondition_9 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, icoXRep (weierstrassCurveLaurentSeries K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def CorollariesCondition_455 : Prop :=
  WeierstrassCurveVariableChange_3 → WeierstrassCurveToAffineCondition → CharZeroToAffineCondition_9

def CharZeroToAffineCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, ConstantCoeffIcoXRepCondition p j₀ T φ

def CorollariesCondition_281 : Prop :=
  CharZeroToAffineCondition → CharZeroToAffineCondition_9 → CharZeroToAffineCondition_8 → CharZeroToAffineCondition_6

def CharZeroToAffineCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) → ConstantCoeffIcoXRepCondition p j₀ T φ →
      CorollariesCondition_14 p j₀ (coeff 1 φ)

def CharZeroToAffineCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (x₁ toAffinePoint_54 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) → ConstantCoeffIcoXRepCondition p j₀ T φ →
      PowerSeriesCoeffCondition (j₀ : K) (coeff 1 φ) φ

def CorollariesCondition_388 : Prop :=
  CharZeroToAffineCondition_6 → CharZeroToAffineCondition_3 → CharZeroToAffineCondition_5 → CharZeroWeierstrassCurveCondition

def CorollariesCondition_307 : Prop := NumberFieldWeierstrassCurveCondition_60 → CharZeroWeierstrassCurveCondition_3

end Corollaries
