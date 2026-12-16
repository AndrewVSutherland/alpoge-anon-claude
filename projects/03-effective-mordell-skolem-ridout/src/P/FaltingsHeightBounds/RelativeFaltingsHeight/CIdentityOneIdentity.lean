module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

private lemma sumIdentity_467 {g : ℕ} (M k : ℕ) (c : CharZeroDerivationRankGermData g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma expEqOne_23 {g : ℕ} (M k : ℕ) (c : CharZeroDerivationRankGermData g M) :
    ‖expInProof_14 M k c‖ = 1 := by
  rw [expInProof_14, sumIdentity_467]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma cIdentity_31 {g M : ℕ} (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) :
    modLt hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [modLt, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma oneIdentity_194 {g M : ℕ} (c : CharZeroDerivationRankGermData g M) : expInProof_14 M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [expInProof_14, h]

theorem cIdentityOneIdentity : ExpModLtCondition :=
  fun _ _ hM k => ⟨expEqOne_23 _ k, cIdentity_31 hM, oneIdentity_194⟩

end Arithmetic.AbelianHeights
