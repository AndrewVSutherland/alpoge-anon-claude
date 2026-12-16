import P.TranscendenceValuations.ProjectiveLineMaps.IsPreperiodicPt

set_option autoImplicit false

namespace ProjectiveLineBounds
open ProjectiveLineDynamics

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def SmallPointsPolyBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
    (∀ x ∈ T, canonicalHeight f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def PreperiodicPolyBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
    (∀ x ∈ T, IsPreperiodicPt f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def EllipticTorsionPolyBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def HeightGapPolyBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (x : Option K),
    ¬ IsPreperiodicPt f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ canonicalHeight f x

end ProjectiveLineBounds
