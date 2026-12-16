import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge.OfFunCondition_2
open Matrix
open scoped InnerProductSpace

theorem traceIdentity_5 {m r : Type} [Fintype m] [Fintype r] [DecidableEq r] {U : Matrix m r ℂ} (A : Matrix r r ℂ) (h : Uᴴ * U = 1) :
    trace ((U * A * Uᴴ)ᴴ * (U * A * Uᴴ)) = trace (Aᴴ * A) := by
  have : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * (Uᴴ * U) * A * Uᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [this, h, Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

theorem normIdentity_28 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {x y : F} (h : ⟪x, x⟫_ℂ = ⟪y, y⟫_ℂ) : ‖x‖ = ‖y‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x, norm_eq_sqrt_re_inner (𝕜 := ℂ) y, h]

end ProjectiveVarieties.Hodge.OfFunCondition_2
