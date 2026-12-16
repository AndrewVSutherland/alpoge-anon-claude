module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private def arithmeticAbelianHeights_160 (p : arithmeticAbelianHeights g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def arithmeticAbelianHeights_146 (p : arithmeticAbelianHeights g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  arithmeticAbelianHeights_160 p * X p.1.1 p.1.2

private lemma sumEqX_2 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : arithmeticAbelianHeights g, arithmeticAbelianHeights_146 p X • matrixInProof_67 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : arithmeticAbelianHeights g)]
  · simp only [Matrix.smul_apply, matrixInProof_67, Matrix.add_apply, Matrix.single_apply,
      arithmeticAbelianHeights_146, arithmeticAbelianHeights_160, smul_eq_mul]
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

private lemma normLeOneInProof_30 (p : arithmeticAbelianHeights g) : ‖arithmeticAbelianHeights_160 p‖ ≤ 1 := by
  unfold arithmeticAbelianHeights_160
  split_ifs <;> norm_num

private lemma normGt_12 {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : arithmeticAbelianHeights g => arithmeticAbelianHeights_146 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold arithmeticAbelianHeights_146
  rw [norm_mul]
  calc ‖arithmeticAbelianHeights_160 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact normLeOneInProof_30 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma matrixIdentity_946 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (isSymmInProof_33 : τ''.IsSymm) : matrixInProof_77 τ (fun p => arithmeticAbelianHeights_146 p (τ'' - τ)) = τ'' := by
  unfold matrixInProof_77
  rw [sumEqX_2 (isSymmInProof_33.sub hτ)]
  abel

theorem mulPosDvdTrans : ArithmeticAbelianHeightsCondition_296 := by
  intro argumentInProof_27 argumentInProof_17 hconvInProof g
  obtain ⟨M₁, hM₁, maxLtIff_3⟩ := argumentInProof_27 g
  obtain ⟨M₂, hM₂, maxLtIff_2⟩ := hconvInProof g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, hTne⟩ := argumentInProof_17 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, withBoundary_3, hparImpl⟩ := maxLtIff_2 M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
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
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := maxLtIff_3 M hM h1 x hxZImpl ⟨T, hT, maxLtIff_4.1⟩ ⟨c, maxLtIff_4.2⟩
  obtain ⟨τ'', z', s', r', isSymmInProof_33, heq, mvPolynomialEval_45, hDistEqBy_8, hPolynomialIdentity_3, hrε⟩ := hparImpl τ' z s r hτ' maxLtIff
  refine ⟨(fun p => arithmeticAbelianHeights_146 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨normGt_12 hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, hPolynomialIdentity_3, hrε⟩
    · simpa only [Matrix.sub_apply] using mvPolynomialEval_45 i j
    · simpa only [Pi.sub_apply] using hDistEqBy_8 j
  · show elimInProof_13 M (matrixInProof_77 τ _) z' s' r' = _
    rw [matrixIdentity_946 hτ.1 isSymmInProof_33.1]
    exact heq

end Arithmetic.AbelianHeights
