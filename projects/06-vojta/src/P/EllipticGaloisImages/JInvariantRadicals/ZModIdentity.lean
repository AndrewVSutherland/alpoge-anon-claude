module
public import P.EllipticGaloisImages.JInvariantRadicals.MatrixZModEqPow

@[expose] public section

namespace Corollaries

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem zModIdentity_120 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (zMod_12 X Y) * ZMod.stdAddChar (zMod_12 Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (zMod_12 X Y) * ZMod.stdAddChar (zMod_12 Y Z) * f Z =
      ZMod.stdAddChar (zMod_12 Y (X + Z)) * f Z := by
    intro Y Z
    rw [addIdentity_206, AddChar.map_add_eq_mul, addIdentityEq X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, matrixZModEqPow_2, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end Corollaries
