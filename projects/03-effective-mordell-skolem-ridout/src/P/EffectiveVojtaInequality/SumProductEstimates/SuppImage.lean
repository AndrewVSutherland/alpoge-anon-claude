module
public import P.EffectiveVojtaInequality.SumProductEstimates.OneIdentity
public import P.EffectiveVojtaInequality.SumProductEstimates.IcoLeLam
public import P.EffectiveVojtaInequality.SumProductEstimates.LogCondition

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumPropSumProductRightTheory
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory NegMulLogEqOrLtOfLeTheory NatCastCardFilterFilterFalseOfMemTheory
open scoped Classical

variable {Ω α β γ : Type}

def suppImage (μ : matrixInProof_18 Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.arithmeticOrder (fun ω => lam ω = l) *
    logInProof_22 (μ.arithmeticOrder (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.arithmeticOrder (fun ω => lam ω = l))

private theorem valueNonneg_148 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem unfoldMatrixLe_5 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem propextEq_2 (μ : matrixInProof_18 Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.arithmeticOrder E = μ.arithmeticOrder F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem valueNonneg_442 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.arithmeticOrder E / μ.arithmeticOrder F ∧ μ.arithmeticOrder E / μ.arithmeticOrder F ≤ 1 :=
  ⟨div_nonneg (valueNonneg_148 μ hμ E) (valueNonneg_148 μ hμ F), div_le_one_of_le₀ (unfoldMatrixLe_5 μ hμ h) (valueNonneg_148 μ hμ F)⟩

theorem suppImageNonneg (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ suppImage μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (valueNonneg_148 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := valueNonneg_442 μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (pLeLog h0 h1)

theorem suppIdentity_15 (μ : matrixInProof_18 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.suppInProof B Y = ∑ y ∈ μ.supp.image Y,
      negMulLogInProof_3 (μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) (μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold matrixInProof_18.suppInProof
  rw [suppIdentity_4]
  unfold matrixInProof_18.existsNeZeroInjective
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := addIdentity_137 μ B (fun ω => Y ω = y)
  unfold negMulLogInProof_3
  rw [h]

theorem suppIdentity_21 (μ : matrixInProof_18 Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.suppInProof B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLogInProof_3 (μ.arithmeticOrder fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.arithmeticOrder fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        negMulLogInProof_3 (μ.arithmeticOrder fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.arithmeticOrder fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [suppIdentity_15]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply propextEq_2; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.arithmeticOrder E = 0 := by
      intro E hE
      unfold matrixInProof_18.arithmeticOrder
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [negMulLogInProof_3]

theorem suppImageBound_5 (hL : MatrixLogCondition) {ε θ : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hθ : LogCondition_28 ε θ) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.SuppCondition_2 W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.arithmeticOrder (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.arithmeticOrder (fun ω => P (lam ω) (Z ω)) * μ.arithmeticOrder (fun ω => Q (V ω)))
    (hLamIdentity_15 : ∀ l, 2 * μ.arithmeticOrder (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => lam ω = l)
    (hNCImpl : ∀ k : ℤ, 0 ≤ k → μ.suppInProof (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.suppInProof (fun ω => k < Z ω) lam < μ.suppInProof (fun ω => k < Z ω) W)
    (R a n r : ℕ) (hRLeA : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.arithmeticOrder (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.arithmeticOrder (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    suppImage μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (suppImage μ Z lam R + μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω) with algebraMapInProof_188
  set SubmoduleCondition_4 := suppImage μ Z lam ((a + n - 1 : ℕ) : ℝ) with submoduleConditionSuppImage
  set FinrankAbsoluteValueCondition := suppImage μ Z lam R with suppImageLam
  have hw0 : 0 ≤ w := valueNonneg_148 μ hμ _
  have hSubMemIdeal : 0 ≤ FinrankAbsoluteValueCondition := suppImageNonneg μ hμ Z lam _
  have hValuePos_26 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with hs_defImpl
  have hs : s.card = n := by simp [hs_defImpl]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have hr2Impl : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have hInrMembership : ∑ l ∈ μ.supp.image lam, μ.arithmeticOrder (fun ω => lam ω = l) = 1 := by
    have h := suppIdentity μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold matrixInProof_18.arithmeticOrder
    simpa using hμ.2
  have hupImpl : ∑ k ∈ s, μ.suppInProof (fun ω => k < Z ω) W ≤ ε / 128 * n * (FinrankAbsoluteValueCondition + w) := by
    calc ∑ k ∈ s, μ.suppInProof (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (negMulLogInProof_3 (μ.arithmeticOrder fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.arithmeticOrder fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              negMulLogInProof_3 (μ.arithmeticOrder fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.arithmeticOrder fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdetImpl : μ.SuppCondition_2 W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' hScIdentity_4 h
            have h' := hW ω hω ω' hScIdentity_4 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 hdetImpl
          rw [suppIdentity_21] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (negMulLogInProof_3 (μ.arithmeticOrder fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.arithmeticOrder fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              negMulLogInProof_3 (μ.arithmeticOrder fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.arithmeticOrder fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.arithmeticOrder (fun ω => lam ω = l) *
            logInProof_22 (μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.arithmeticOrder (fun ω => lam ω = l)) +
            μ.arithmeticOrder (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hdownImpl := icoLeLam μ hμ Z V lam hind l R a n r hRLeA θ hV₁
          have hLamIdentity_66 := icoLeLam_2 μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine sumLeLog_6 hε hSubMemPow hθ s n hs _ _ _ _ _ _ w
            (fun k _ => valueNonneg_148 μ hμ _) (fun k _ => valueNonneg_148 μ hμ _)
            (fun k _ => valueNonneg_148 μ hμ _) (fun k _ => valueNonneg_148 μ hμ _) ?_ ?_ hp0
            (unfoldMatrixLe_5 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine unfoldMatrixLe_5 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact unfoldMatrixLe_5 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.arithmeticOrder (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.arithmeticOrder (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => propextEq_2 μ fun ω => and_assoc.symm
              _ ≤ _ := hdownImpl
              _ ≤ _ := mul_le_mul_of_nonneg_right hr2Impl hp0
          · calc ∑ k ∈ s, μ.arithmeticOrder (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.arithmeticOrder (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => propextEq_2 μ fun ω => and_assoc.symm
              _ ≤ _ := hLamIdentity_66
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right hr2Impl hp0
                nlinarith
      _ = ε / 128 * n * (FinrankAbsoluteValueCondition + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hInrMembership, one_mul]
          rfl
  have hlowImpl : ∀ k ∈ s, SubmoduleCondition_4 / 2 ≤ μ.suppInProof (fun ω => k < Z ω) lam := by
    intro k hk
    have hk0Impl : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have hkT : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (suppBound_2 μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (valueNonneg_148 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := valueNonneg_442 μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := valueNonneg_442 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact logBound_95 h0
        (div_le_div_of_nonneg_right (unfoldMatrixLe_5 μ hμ himp) (valueNonneg_148 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (hLamIdentity_15 l)
      have := unfoldMatrixLe_5 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra hcon'
  have hcon := not_le.mp hcon'
  have onePointZMod_41 : 0 < SubmoduleCondition_4 := lt_of_le_of_lt (by positivity) hcon
  have hNeInProof : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (SubmoduleCondition_4 / 2) < μ.suppInProof (fun ω => k < Z ω) W := by
    intro k hk
    have hl := hlowImpl k hk
    have hk0Impl : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases hNCImpl k hk0Impl with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty hNeInProof hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum hupImpl
  have e1 : (n : ℝ) * (ε * (SubmoduleCondition_4 / 2)) = (n * ε / 2) * SubmoduleCondition_4 := by ring
  have e2 : ε / 128 * n * (FinrankAbsoluteValueCondition + w) = (n * ε / 2) * ((FinrankAbsoluteValueCondition + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end Corollaries.SumProduct.SumPropSumProductRightTheory
