import P.EffectiveHeightBounds.FormHeights.InfiniteNorm

namespace Arithmetic.Roth.Subspace

def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def SingleBoundCondition : Prop := ArithmeticRothCondition_10 singleBound fun n => 4 ^ n * (n + 1) ^ 2

end Arithmetic.Roth.Subspace
