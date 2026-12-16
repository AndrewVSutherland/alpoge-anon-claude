import P.TranscendenceValuations.ProjectiveLineMaps.ProjectiveLineEndomorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

def IsPreperiodicPt {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineEndomorphism K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.arithmeticActionImpl^[n] (homogeneousCoords x) = c • f.arithmeticActionImpl^[m] (homogeneousCoords x)

def ContainsSpecialLinearNumberField_5 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinearImpl de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
        (∀ x ∈ T, IsPreperiodicPt f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end ProjectiveLineDynamics
