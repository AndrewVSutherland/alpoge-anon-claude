module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private theorem siegelMatrix_2 (g : ℕ) : SiegelImpl (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem frameMembership_4 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : frameInProof_23 M τ ∈ frameInProof_39 g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [frameInProof_23]

private theorem evalIdentity_479 {g M : ℕ} (T : Finset (CharZeroDerivationRankGermData g M))
    (x : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (mvPolynomialInProof_24 T)) = eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) := by
  rw [eval_rename]
  rfl

theorem dvdTransDvdMulRight_2 : ArithmeticAbelianHeightsCondition_134 := by
  intro argumentInProof_27 argumentInProof_17 g
  obtain ⟨M₀, hOneBound_23, hM⟩ := argumentInProof_27 g
  refine ⟨4 * M₀, by omega, fun M hMPos hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have hDvdTransIdentity_3 : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, hTne⟩ := argumentInProof_17 g M hMPos h4 _ (siegelMatrix_2 g)
  refine ⟨rename Sum.inl (mvPolynomialInProof_24 T), ⟨_, siegelMatrix_2 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [evalIdentity_479]
    exact hTne
  · have hz : x ∈ zeroLocus ℂ (idealMvPolynomial_19 g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (frameMembership_4 (M := M) hτ)
    rw [evalIdentity_479] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M hMPos hDvdTransIdentity_3 x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end Arithmetic.AbelianHeights
