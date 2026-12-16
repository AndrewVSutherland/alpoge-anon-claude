module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumEqZeroIffOfNonposSumProductTheory
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem suppIdentity_6 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.arithmeticOrder fun ω₁ => E (ω₁, ω₂) := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.inlMemInr
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem existsSupp_2 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.inlMemInr μ₂).arithmeticOrder E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.arithmeticOrder fun ω₁ => E (ω₁, ω₂) := by
  by_contra hNeInProof
  push Not at hNeInProof
  rw [suppIdentity_6] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.arithmeticOrder fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNeInProof ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.arithmeticOrder fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.arithmeticOrder fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have hzeroImpl := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNeInProof ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (hzeroImpl ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [hNeInProof ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end Corollaries.SumProduct.SumEqZeroIffOfNonposSumProductTheory
