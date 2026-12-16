module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumProductSumFilterTheory
open Finset
open scoped Classical

variable {Ω₁ Ω₂ carrierInProof_26 : Type}

theorem matrixBound_162 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierInProof_26) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → carrierInProof_26 → Prop) : ∃ b₀ ∈ B, (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → carrierInProof_26 → Prop, (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [matrixInProof_18.arithmeticOrder, matrixInProof_18.iocLeB, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl

end Corollaries.SumProduct.SumProductSumFilterTheory
