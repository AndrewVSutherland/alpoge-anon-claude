module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def icoXRep_2 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def icoXRep_3 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def weierstrassCurve_4 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * icoXRep_2 W p T / 2
  a₆ := W.a₆ - W.b₂ * icoXRep_2 W p T / 2 - 7 * icoXRep_3 W p T / 2

def NumberFieldWeierstrassCurveCondition_60 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrassCurve_4 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def NumberFieldWeierstrassCurveCondition_63 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def NumberFieldWeierstrassCurveCondition_72 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def CorollariesCondition_452 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_5 → NumberFieldWeierstrassCurveCondition_60

def CorollariesCondition_291 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → WeierstrassCurvePeriodPairCondition_3 → NumberFieldWeierstrassCurveCondition_63

def LiftCondition_80 : Prop :=
  NumberFieldWeierstrassCurveCondition_60 → NumberFieldWeierstrassCurveCondition_63 → NumberFieldWeierstrassCurveCondition_72 → NumberFieldWeierstrassCurveCondition_36

end Corollaries
