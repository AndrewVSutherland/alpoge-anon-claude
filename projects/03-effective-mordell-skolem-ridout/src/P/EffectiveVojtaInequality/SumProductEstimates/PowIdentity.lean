module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SqSumDivLeSumSqDivMonotoneFilterTheory
open Finset
open scoped Classical

variable {Ω α γ : Type}

private lemma valueNonneg_44 {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  sum_nonneg fun ω _ => hμ.1 ω

private lemma unfoldMatrixLe {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω

private lemma suppIdentity_10 (μ : matrixInProof_18 Ω) (E : Ω → Prop) :
    μ.arithmeticOrder E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [matrixInProof_18.arithmeticOrder, sum_filter]

private lemma suppIdentity_18 (μ : matrixInProof_18 Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.arithmeticOrder E = ∑ w ∈ μ.supp.image W, μ.arithmeticOrder (fun ω => W ω = w ∧ E ω) := by
  have hmapImpl : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold matrixInProof_18.arithmeticOrder
  rw [← sum_fiberwise_of_maps_to hmapImpl]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem powIdentity_306 (μ : matrixInProof_18 Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.SuppCondition) (hκ : 0 ≤ κ) (h : κ ≤ μ.arithmeticOrder fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.mvPolynomialIffAeval_2 W).arithmeticOrder fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with hgood
  set p : γ → ℝ := fun w => μ.arithmeticOrder fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.arithmeticOrder fun ω => W ω = w ∧ good ω with ha
  set evalDistinct := μ.supp.image W with himgImpl
  have hsum : μ.arithmeticOrder good = ∑ w ∈ evalDistinct, a w := suppIdentity_18 μ W good
  have honeImpl : ∑ w ∈ evalDistinct, p w = 1 := by
    have := suppIdentity_18 μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [matrixInProof_18.arithmeticOrder] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => valueNonneg_44 hμ _
  have hap : ∀ w, a w ≤ p w := fun w => unfoldMatrixLe hμ fun ω hω => hω.1
  have hElimIdentity_3 : ∑ w ∈ evalDistinct, a w ^ 2 / p w ≤ (μ.mvPolynomialIffAeval_2 W).arithmeticOrder fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.mvPolynomialIffAeval_2 W).arithmeticOrder fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, hgood] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (valueNonneg_44 hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have hinImpl : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [suppIdentity_10, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl hinImpl]
    have hmapImpl : ∀ ω ∈ μ.supp, W ω ∈ evalDistinct := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to hmapImpl]
    refine sum_congr rfl fun w _ => ?_
    have hSLeUniv : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl hSLeUniv, ← sum_mul]
    have hfaImpl : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [suppIdentity_10]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [hfaImpl]
    ring
  set S := evalDistinct.filter fun w => 0 < p w with hS
  have hzeroImpl : ∀ w ∈ evalDistinct, w ∉ S → a w = 0 := by
    intro w hw hwS
    have hAevalEqPow : p w ≤ 0 := by
      by_contra hc
      exact hwS (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans hAevalEqPow) (ha0 w)
  have hFinitePlaceEqLog : ∑ w ∈ evalDistinct, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with hAevalEqPow
    · rfl
    · exact hzeroImpl w hw (fun hwS => hAevalEqPow (mem_filter.1 hwS).2)
  have hSqrtEqMulSelfSqrt_2 : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ evalDistinct, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (valueNonneg_44 hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := honeImpl ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => valueNonneg_44 hμ _
  have hIntermediateFieldEqTop_4 : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans hFinitePlaceEqLog).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with hSe | hSneImpl
    · simp [hSe]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) hSneImpl
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ hIntermediateFieldEqTop_4 2
    _ ≤ _ := hcs.trans (hSqrtEqMulSelfSqrt_2.trans hElimIdentity_3)

end Corollaries.SumProduct.SqSumDivLeSumSqDivMonotoneFilterTheory
