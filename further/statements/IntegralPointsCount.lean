import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! A uniform bound for integral points on elliptic curves in short Weierstrass form: for all A, B ∈ ℤ with
4A³ + 27B² ≠ 0 and gcd(A, B) dividing a power of 6, the curve y² = x³ + Ax + B has at most `ackBound14 0`
= ack 14 5 integral points (x, y) ∈ ℤ² (Ackermann function).
Proved in the source as `Arithmetic.ComputableAckLeAckTheory.integralPoints_card_le` (project 07). -/

namespace IntegralPointsCount

def IntegralPointsBound (B : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
  {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def ackBound14 (g : ℕ) : ℕ := ack 14 (g + 5)

def Statement : Prop := IntegralPointsBound (ackBound14 0)

end IntegralPointsCount
