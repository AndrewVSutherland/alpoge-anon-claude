module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open Polynomial

private theorem coeffLeCastRingHom {k : ℕ} {P : ℤ[X]} (hk : P.natDegree ≤ k)
    (j : ℕ) : |(P.coeff j : ℝ)| ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure j (P.map (Int.castRingHom ℂ))
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at h1
  have h2 : (((P.map (Int.castRingHom ℂ)).natDegree.choose j : ℕ) : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (natDegree_map_le.trans hk))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (mahlerMeasure_nonneg _))

theorem oneLeMahlerMeasureOfNeZeroUnfold : PolynomialNatDegreeCondition_13 := by
  intro k P hP hk
  refine ⟨one_le_mahlerMeasure_of_ne_zero hP, ?_⟩
  unfold arithmeticRoth_4 supportInProof
  exact ciSup_le fun j => coeffLeCastRingHom hk j

end Arithmetic.Roth.Subspace
