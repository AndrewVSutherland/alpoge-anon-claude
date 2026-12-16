module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.NeCommFilterFilterTheory
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem existsSupp [Nonempty α] (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.arithmeticOrder (fun ω => X ω ≠ m (W ω)) ≤ (μ.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨submoduleBinaryPolynomial, hPW⟩ : ∃ submoduleBinaryPolynomial : γ → ℝ, ∀ b, submoduleBinaryPolynomial b = μ.arithmeticOrder fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨hArithmeticOrder_2, hArithmeticOrder_4⟩ : ∃ hArithmeticOrder_2 : α → γ → ℝ, ∀ a b, hArithmeticOrder_2 a b = μ.arithmeticOrder fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → hArithmeticOrder_2 (X ω) b ≤ hArithmeticOrder_2 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => hArithmeticOrder_2 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have hSupp_4 : ∀ a b, hArithmeticOrder_2 a b ≤ submoduleBinaryPolynomial b := fun a b => by
    rw [hArithmeticOrder_4, hPW]; unfold matrixInProof_18.arithmeticOrder
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have hSupp_9 : ∀ a b, 0 ≤ hArithmeticOrder_2 a b := fun a b => by
    rw [hArithmeticOrder_4]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = submoduleBinaryPolynomial b - hArithmeticOrder_2 a b := by
    intro a b
    rw [hPW, hArithmeticOrder_4, matrixInProof_18.arithmeticOrder, matrixInProof_18.arithmeticOrder, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have hElimIdentity_3 : (μ.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / submoduleBinaryPolynomial (W ω) * (submoduleBinaryPolynomial (W ω) - hArithmeticOrder_2 (X ω) (W ω)) := by
    unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [hPW]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [hElimIdentity_3]
  calc μ.arithmeticOrder (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (submoduleBinaryPolynomial b - hArithmeticOrder_2 (m b) b) := by
        rw [matrixInProof_18.arithmeticOrder, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / submoduleBinaryPolynomial b * (submoduleBinaryPolynomial b - hArithmeticOrder_2 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have hsbImpl : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = submoduleBinaryPolynomial b := by rw [hPW, matrixInProof_18.arithmeticOrder]
        rw [hsbImpl]
        rcases (hSupp_9 (m b) b).trans (hSupp_4 (m b) b) |>.eq_or_lt with h0 | h0
        · have := hSupp_4 (m b) b
          rw [← h0] at this ⊢
          have h' : hArithmeticOrder_2 (m b) b = 0 := le_antisymm this (hSupp_9 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / submoduleBinaryPolynomial (W ω) * (submoduleBinaryPolynomial (W ω) - hArithmeticOrder_2 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((hSupp_9 (X ω) (W ω)).trans (hSupp_4 _ _)))
        linarith [hm (W ω) ω hω rfl]

end Corollaries.SumProduct.NeCommFilterFilterTheory
