module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private lemma oneIdentity_69 (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : CharZeroDerivationRankGermData 0 M) : expInProof_2 M τ z c = 1 := by
  simp [expInProof_2, tsum_fintype]

private lemma expEqOne_21 (M k : ℕ) (c : CharZeroDerivationRankGermData 0 M) :
    expInProof_14 M k c = 1 := by
  simp [expInProof_14]

theorem oneIdentityMulOne : ArithmeticAbelianHeightsCondition_100 := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [expInProof, oneIdentity_69, expEqOne_21]
  · simp only [oneIdentity_69, expEqOne_21, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end Arithmetic.AbelianHeights
