import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ThetaCharacteristics.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem mulEqPow_10 (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end ThetaCharacteristics.K
