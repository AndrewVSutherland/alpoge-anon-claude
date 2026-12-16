module

public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ThetaEmbeddingBounds

variable {g : ℕ}

private def arithmeticAbelianHeights_247 (p : arithmeticAbelianHeights g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def arithmeticAbelianHeights_167 (p : arithmeticAbelianHeights g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  arithmeticAbelianHeights_247 p * X p.1.1 p.1.2

private lemma sumEqD {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : arithmeticAbelianHeights g, arithmeticAbelianHeights_167 p X • matrixInProof_67 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : arithmeticAbelianHeights g)]
  · simp only [Matrix.smul_apply, matrixInProof_67, Matrix.add_apply, Matrix.single_apply,
      arithmeticAbelianHeights_167, arithmeticAbelianHeights_247, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ hNeInProof
    simp only [Matrix.smul_apply, matrixInProof_67, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact hNeInProof (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact hNeInProof (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma normLeOneInProof_48 (p : arithmeticAbelianHeights g) : ‖arithmeticAbelianHeights_247 p‖ ≤ 1 := by
  unfold arithmeticAbelianHeights_247
  split_ifs <;> norm_num

private lemma normGt_10 {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : arithmeticAbelianHeights g => arithmeticAbelianHeights_167 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold arithmeticAbelianHeights_167
  rw [norm_mul]
  calc ‖arithmeticAbelianHeights_247 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact normLeOneInProof_48 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma matrixIdentity_976 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (isSymmInProof_33 : τ''.IsSymm) : matrixInProof_77 τ (fun p => arithmeticAbelianHeights_167 p (τ'' - τ)) = τ'' := by
  unfold matrixInProof_77
  rw [sumEqD (isSymmInProof_33.sub hτ)]
  abel

theorem hballMetric_2 : ArithmeticAbelianHeightsCondition_97 := by
  intro argumentInProof_17 g M hM h4 maxLtIff_3 maxLtIff_2 τ z₀ hτ hz₀ U hU
  obtain ⟨T, hT, hTne⟩ := argumentInProof_17 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, withBoundary_3, hparImpl⟩ := maxLtIff_2 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have withBoundary_2 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (mvPolynomialInProof_24 T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : elimInProof_14 M τ z₀ ∈ O₁ := ⟨hTne, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (withBoundary_2.mem_nhds hp₀) withBoundary_3, ?_⟩
  rintro x ⟨hxZImpl, maxLtIff_4, maxLtIff⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := maxLtIff_3 x hxZImpl ⟨T, hT, maxLtIff_4.1⟩ ⟨c, maxLtIff_4.2⟩
  obtain ⟨τ'', z', s', r', isSymmInProof_33, heq, mvPolynomialEval_45, hDistEqBy_8, hPolynomialIdentity_3, hrε⟩ := hparImpl τ' z s r hτ' maxLtIff
  refine ⟨(fun p => arithmeticAbelianHeights_167 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨normGt_10 hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, hPolynomialIdentity_3, hrε⟩
    · simpa only [Matrix.sub_apply] using mvPolynomialEval_45 i j
    · simpa only [Pi.sub_apply] using hDistEqBy_8 j
  · change elimInProof_13 M (matrixInProof_77 τ _) z' s' r' = _
    rw [matrixIdentity_976 hτ.1 isSymmInProof_33.1]
    exact heq

end Arithmetic.AbelianHeights
