import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.HasSumGtDigamma
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivLeLog2


namespace DeductionImpl
namespace Core

open Complex

theorem hasSumGtDigamma_2 (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact DigammaEulerMascheroniConstantTheory.hasSumGtDigamma z hz

theorem logDerivLeLog (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact DigammaEulerMascheroniConstantTheory.logDerivLeLog_2 σ t h₂ h₃

end Core
end DeductionImpl
