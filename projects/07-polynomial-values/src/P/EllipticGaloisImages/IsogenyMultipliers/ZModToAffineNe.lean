module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity2
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

theorem zModToAffineNe (hF : PeriodPairLatticeCondition) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : CorollariesCondition_2 W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : InjectiveRangeCondition_3 W p e) {ω : ℂ}
    {t n : ℤ} (hPowEqMul_2 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (hAddIdentity_23 : ∀ γ ∈ multipliersInProof L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 W L z) = toAffinePoint_3 W L (ω * z)) (c : ZMod p) :
    matrixZMod_9 e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set toAffinePoint_50 : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with toAffinePoint_55
  have hMulLeLam : ∀ z, toAffinePoint_50 (toAffinePoint_3 W L z) = toAffinePoint_3 W L ((ω - m) * z) := by
    intro z
    have hmul : m • toAffinePoint_3 W L z = toAffinePoint_3 W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (toAffinePoint_13 hF hL) m z).symm
    have hsub : toAffinePoint_3 W L (ω * z - m * z) =
        toAffinePoint_3 W L (ω * z) - toAffinePoint_3 W L (m * z) :=
      map_sub (toAffinePoint_13 hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have hkill : ∀ a, toAffinePoint_50 (e a) = 0 := by
    intro a
    have h1 := matrixZModIdentity_8 (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [toAffinePoint_55, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := hAddIdentity_23 _ ((multipliersIff hF hL hL he hMulLeLam).1 hkill)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hEqImpl : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have himImpl : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im hEqImpl
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 himImpl with h0 | h0
  ·
    have hreImpl := congrArg Complex.re hPowEqMul_2
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at hreImpl
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end Corollaries
