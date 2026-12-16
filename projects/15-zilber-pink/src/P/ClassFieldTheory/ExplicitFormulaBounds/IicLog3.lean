import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction
import P.ClassFieldTheory.ExplicitFormulaBounds.IicLog4
import P.ClassFieldTheory.ExplicitFormulaBounds.LogBound2
import P.ClassFieldTheory.ExplicitFormulaBounds.IicLog

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

theorem iicLog (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (ha1Impl : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hbpImpl : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hArithmeticFunctionBound : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logInProof_50 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - StarIdentityConstantCoeffCondition x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact iicLog_2 a b l n hl hn ha ha0 ha1Impl hb hbpImpl hArithmeticFunctionBound x hx h
  · have expInProof_148 : (16 : ℝ) ≤ x := by linarith
    exact (iicLog_3                     a b l n hl hn ha ha0 ha1Impl hb hbpImpl hArithmeticFunctionBound hψ x expInProof_148).trans
      (logBound_351 l                       n x hl hn h.le)

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
