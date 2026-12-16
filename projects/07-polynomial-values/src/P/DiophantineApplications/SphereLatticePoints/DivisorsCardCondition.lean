module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting

def factorialInProof_8 (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def DivisorsCardCondition_2 : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ factorialInProof_8 n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end Arithmetic.IntegerPointCounting
