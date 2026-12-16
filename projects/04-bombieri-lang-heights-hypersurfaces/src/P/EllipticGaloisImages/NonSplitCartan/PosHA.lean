module
public import P.EllipticGaloisImages.ProductFormula.LogBound

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem posHA : NumberFieldHeightOneSpectrum_4 := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg hSphereMembership hExpBound_8
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := logBound_191 (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg hSphereMembership hExpBound_8
  have hFinrankIdentity : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have differentiableOnEqExp : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := hFinrankIdentity j₁
    have := hFinrankIdentity j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have hC0Impl : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg hC0Impl hX]

end Corollaries
