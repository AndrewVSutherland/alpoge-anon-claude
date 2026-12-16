module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition9

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem zeroLocusInclusion (g M : ℕ) :
    matrixSiegel g M ⊆ zeroLocus ℂ (idealMvPolynomial_10 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem oneSmulEq_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    elimMatrix M τ (0, z₀, 1, 1) = elimInProof_14 M τ z₀ := by
  have h0 : matrixInProof_77 τ 0 = τ := by simp [matrixInProof_77]
  simp only [elimMatrix, elimInProof_13, h0, one_smul]
  rfl

private theorem evalIdentity_196 {M : ℕ} (T : Finset (CharZeroDerivationRankGermData g M)) (c : CharZeroDerivationRankGermData g M)
    (x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    eval x (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (mvPolynomialInProof_24 T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem dvdMulRightMulRight : ArithmeticAbelianHeightsCondition_323 := by
  intro argumentInProof_17 ihxInProof reflInProof_13 hHcardIdentity smoothModel g
  obtain ⟨M₁, hM₁, hI⟩ := reflInProof_13 g
  obtain ⟨M₂, hM₂, hC⟩ := hHcardIdentity g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := argumentInProof_17 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : elimInProof_14 M τ z₀ ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) := by
    refine zeroLocusInclusion g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have hEvalDistinct : eval (elimInProof_14 M τ z₀) (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c)) ≠ 0 := by
    rw [evalIdentity_196]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      elimMatrix M τ w ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) := fun w hw =>
    zeroLocusInclusion g M
      ⟨matrixInProof_77 τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := smoothModel _ (idealMvPolynomial_10 g M) (ihxInProof g M hM)
    (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c)) (elimInProof_14 M τ z₀) hp hEvalDistinct _
    (elimMatrix M τ) _ _ hV hw₀ hsmooth hinj (oneSmulEq_4 M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [evalIdentity_196] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end Arithmetic.AbelianHeights
