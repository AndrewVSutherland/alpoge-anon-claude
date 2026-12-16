module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private lemma valueEqZero_954 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M} {ε : CharZeroDerivationRankGermData g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * expInProof M τ (σ c) = 0) (c : CharZeroDerivationRankGermData g M) :
    expInProof M τ c = 0 := by
  have hNeInProof : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hNeInProof

theorem normZeroISupConstZero : MatrixDetCondition_18 := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb hvImpl hκ
  subst hκ
  have h : ∀ c, ε c * expInProof M τ (σ c) = 0 := fun c => by
    simpa using congrFun hvImpl c
  have hsup : (⨆ c, ‖expInProof M τ c‖) = 0 := by
    simp only [valueEqZero_954 hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end Arithmetic.AbelianHeights
