import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBoundsCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

theorem addLePow_46 (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (hAddLeS_2 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have h6Impl : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h8Impl : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ h6Impl
      _ = S ^ 8 := by ring
  omega

theorem arithmeticRoth_41 : ExplicitBoundsCondition_31 := by
  intro N q d t u _ _
  simp only [explicitBounds_46, primeWittVector]
  refine addLePow_46 _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
