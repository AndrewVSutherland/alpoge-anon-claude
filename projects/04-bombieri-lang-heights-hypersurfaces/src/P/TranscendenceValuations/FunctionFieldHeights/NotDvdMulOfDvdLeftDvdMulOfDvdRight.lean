import Mathlib
import P.TranscendenceValuations.FunctionFieldHeights.CoeMkSubsetAdjoin
import P.TranscendenceValuations.MordellLangCurves.TwoLePrime

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights
noncomputable section

theorem notDvdMulOfDvdLeftDvdMulOfDvdRight {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end ValuationHeightToolkit
