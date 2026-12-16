import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates

noncomputable section

def isElliptic : ℝ := 10 ^ 1800

def isElliptic_2 : ℝ := 180

def IsEllipticCondition : Prop := NumberFieldWeierstrassCurveCondition_53 isElliptic isElliptic_2

def NumberFieldWeierstrassCurveCondition_70 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
        (N : ℝ) ≤ 6 * isElliptic ^ 2 * (2 * isElliptic_2 * (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ (k1Impl + 2)) ^ (2 * isElliptic_2)

theorem unfoldOneLePow_2 (hA : NumberFieldWeierstrassCurveCondition_29) (hIE : IsEllipticCondition) : NumberFieldWeierstrassCurveCondition_70 := by
  intro A B hA1 hU K _ _ W _ N hcmImpl hs
  exact hA A B isElliptic isElliptic_2 hA1 hU (by unfold isElliptic; exact one_le_pow₀ (by norm_num)) (by unfold isElliptic_2; norm_num) hIE K W N hcmImpl hs

end

end IsogenyEstimates
