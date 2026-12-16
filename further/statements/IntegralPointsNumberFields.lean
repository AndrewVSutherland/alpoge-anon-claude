import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Integral points on elliptic curves over number fields, uniformly: let F be a number field of degree d and
a, b, c ∈ F with c ≠ 0, absolute logarithmic height `ht c ≤ H` and 4a³ + 27b² ≠ 0. Then the curve
y² = x³ + ax + b has at most `ack 7 (d + H + 5)` points (x, y) ∈ F² whose x is integral at every finite place not
dividing 6c at which some rescaling (u⁴a, u⁶b) is a model with unit discriminant (`IsIntegralAtGoodPlaces a b c x`).
Proved in the source as `Arithmetic.CurveAndDistanceBounds.nfIntegralPoints_card_le` (project 03). -/

namespace IntegralPointsNumberFields

section
open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end

noncomputable section

section
open NumberField Height Module Polynomial

variable {F : Type} [Field F] [NumberField F]

def IsIntegralAtGoodPlaces (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def goodPlaceIntegralPoints (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ IsIntegralAtGoodPlaces a b c p.1}

end

section
open NumberField Height Module Polynomial

def NumberFieldIntegralPointsBound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b c).encard ≤ G (finrank ℚ F + H)

end

end

def Statement : Prop := NumberFieldIntegralPointsBound fun g => ack 7 (g + 5)

end IntegralPointsNumberFields
