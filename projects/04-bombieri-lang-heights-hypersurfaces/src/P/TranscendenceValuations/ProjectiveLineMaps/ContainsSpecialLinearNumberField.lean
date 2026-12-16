import P.TranscendenceValuations.ProjectiveLineMaps.IsPreperiodicPt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

def ContainsSpecialLinearNumberField_7 : Prop :=
  ContainsSpecialLinearImpl 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def ContainsSpecialLinearNumberField_9 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinearImpl de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (x : Option K),
    ¬ IsPreperiodicPt f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ canonicalHeight f x

end ProjectiveLineDynamics
