module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

private theorem fibEqPow (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem fibCondition : FibCondition := fun n => by
  linear_combination 4 * fibEqPow n

end Corollaries
