import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)

private theorem powBoundInProof_646 (a β : ℕ) : a ^ 2 ≤ arithmeticInProof_35 a β := by
  unfold arithmeticInProof_35
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem logBound_672 (a β : ℕ) : logInProof_15 0 (arithmeticInProof_35 a β) ^ 2 ≤ arithmeticExplicitInequalities_2 a β := by
  unfold arithmeticExplicitInequalities_2
  have h : 1 ≤ logInProof_15 0 (arithmeticInProof_35 a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem derivationNeZero_5 (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    matrixDet_2 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold matrixDet_2
  simp [Matrix.det_isEmpty]

theorem hliftFIdentity : NumberFieldGermCondition_8 := by
  intro hlift pNat_3 hreg fIdentity hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.CoeffEvalCondition X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (fIdentity.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have mulLeAdd : LinearIndependent F (𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have algebraMapSubscheme : MvPolynomialBoundedDegreeCondition_4 (arithmeticInProof_35 a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (arithmeticInProof_35 a β) (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (logBound_672 a β) (hcard.trans (hs.trans (powBoundInProof_646 a β)))
    (pNat_3 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (powBoundInProof_646 a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (derivationNeZero_5 _ _) mulLeAdd algebraMapSubscheme

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
