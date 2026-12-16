import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

noncomputable section

def arithmeticEffectiveForm_6 (l n x : ℝ) : ℝ :=
  (√x * (l * (4 / 25 * Real.log x + 5 / 2) +
        n * (Real.log x ^ 2 / 25 + 3 / 10 * Real.log x + 13 / 2) + 6) +
      (l + n + 1) * (Real.log x ^ 2 / 50 + 16 / 5 * Real.log x + 20) +
      n * (7 / 5 * √x + 2 * x ^ (1 / 3 : ℝ) * Real.log x)) / Real.log x +
    33 * n + 2 / 25 * n * √x +
    (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
    (5 / 2 * l + 8 * n + 6) *
      (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
    11 / 5 * n * x ^ (1 / 3 : ℝ) +
    (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
      20 / Real.log 16) + 3

end

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
