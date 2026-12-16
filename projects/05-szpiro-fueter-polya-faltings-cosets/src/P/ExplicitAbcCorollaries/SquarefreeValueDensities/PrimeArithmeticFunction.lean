module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries

namespace SummablePrimeCondition

def primeArithmeticFunction (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem valueNonneg_413 (n : ℕ) : 0 ≤ primeArithmeticFunction n := by
  unfold primeArithmeticFunction
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem summableGt_9 : Summable fun n : ℕ => primeArithmeticFunction n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold primeArithmeticFunction
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem termNonneg (x : ℝ) (n : ℕ) : 0 ≤ primeArithmeticFunction n / (n : ℝ) ^ x :=
  div_nonneg (valueNonneg_413 n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem depBound_2 (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    primeArithmeticFunction n / (n : ℝ) ^ x ≤ primeArithmeticFunction n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeArithmeticFunction]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (valueNonneg_413 n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end SummablePrimeCondition

open SummablePrimeCondition in
theorem summableOfNonnegOfLe : SummablePrimeCondition := by
  refine ⟨∑' n : ℕ, primeArithmeticFunction n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => primeArithmeticFunction n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (termNonneg x) (depBound_2 x hx.le) summableGt_9
  exact ⟨hs, hs.tsum_le_tsum (depBound_2 x hx.le) summableGt_9⟩

end Arithmetic.PolynomialAbcCorollaries
