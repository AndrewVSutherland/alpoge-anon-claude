import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Torsion of elliptic curves with a polynomial dependence on the degree of the field: an elliptic curve over a
number field `K` has at most `T_4(64^300) · [K:ℚ]^1080` torsion points over `K`, where `T_0(x) = x` and
`T_{i+1}(x) = 2^{T_i(x)}`.
Proved in the source as `ProjectiveLineBounds.ellipticTorsionPolyBound` (project 01). -/

namespace EllipticTorsionPolynomialBound

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def EllipticTorsionPolyBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def Statement : Prop := EllipticTorsionPolyBound

end EllipticTorsionPolynomialBound
