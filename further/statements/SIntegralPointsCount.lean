import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! A uniform bound for S-integral points on elliptic curves in short Weierstrass form: for all A, B ∈ ℤ with
4A³ + 27B² ≠ 0 and no prime p ≥ 5 with p⁴ ∣ A and p⁶ ∣ B, at most `ackBound14 0` = ack 14 5 points (x, y) ∈ ℚ² of
y² = x³ + Ax + B have every prime factor of the denominator of x dividing 6(4A³ + 27B²) (Ackermann function;
affine points only).
Proved in the source as `Arithmetic.ComputableAckLeAckTheory.sIntegralPoints_card_le` (project 07). -/

namespace SIntegralPointsCount

noncomputable section
open NumberField Height Module Polynomial

def SIntegralPointsBound (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

end

def ackBound14 (g : ℕ) : ℕ := ack 14 (g + 5)

def Statement : Prop := SIntegralPointsBound (ackBound14 0)

end SIntegralPointsCount
