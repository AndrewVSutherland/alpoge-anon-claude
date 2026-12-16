import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldWeierstrassCurveCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates

noncomputable section

def NumberFieldFinrankCondition_143 (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    affineHeightImpl t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + logFinrank_8 F t + logNumberField_2 F)

def NumberFieldFinrankCondition_278 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], NumberFieldFinrankCondition_143 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), AddOrderOfAlgebraicClosureCondition W N →
        N ≤ CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) ^ k1Impl ∨
          affineHeightImpl W.j ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ k1Impl * Real.log (6 * N)

def NumberFieldFinrankCondition_230 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → NumberFieldWeierstrassCurveCondition_53 c κ →
    ∀ (K : Type) [Field K] [NumberField K], NumberFieldFinrankCondition_143 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ (k1Impl + 2)) ^ (2 * κ)

def NumberFieldFinrankCondition_276 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], NumberFieldFinrankCondition_143 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
        (N : ℝ) ≤ 6 * isElliptic ^ 2 * (2 * isElliptic_2 * (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ (k1Impl + 2)) ^ (2 * isElliptic_2)

theorem isElliptic_3 {A : ℝ} {B : ℕ} (h : NumberFieldAffineHeightCondition A B) (D : ℕ) : NumberFieldFinrankCondition_143 D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem isElliptic_6 (h : NumberFieldFinrankCondition_278) : NumberFieldWeierstrassCurveCondition_28 := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (isElliptic_3 hU _) W N hs

theorem isElliptic_5 (h : NumberFieldFinrankCondition_230) : NumberFieldWeierstrassCurveCondition_29 := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N hcmImpl hs
  exact h A B c κ hA hc hκ hIE K (isElliptic_3 hU _) W N hcmImpl hs

theorem isElliptic_4 (h : NumberFieldFinrankCondition_276) : NumberFieldWeierstrassCurveCondition_70 := by
  intro A B hA hU K _ _ W _ N hcmImpl hs
  exact h A B hA K (isElliptic_3 hU _) W N hcmImpl hs

end

end IsogenyEstimates
