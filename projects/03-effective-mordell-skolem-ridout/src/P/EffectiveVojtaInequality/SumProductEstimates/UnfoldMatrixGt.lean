module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SndSwapFstSwapTheory
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ carrierInProof_26 α β : Type}

theorem negMulLogIdentity_2 (μ : matrixInProof_18 Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.existsNeZeroInjective X = ∑ x ∈ s, negMulLog (μ.arithmeticOrder fun ω => X ω = x) := by
  unfold matrixInProof_18.existsNeZeroInjective
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [matrixInProof_18.arithmeticOrder, hempty]

theorem subsetUnionLeftSuppEq (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.arithmeticOrder fun ω => E (X ω)) = ν.arithmeticOrder fun ω => E (Y ω)) : μ.existsNeZeroInjective X = ν.existsNeZeroInjective Y := by
  rw [negMulLogIdentity_2 μ X (subset_union_left (s₂ := ν.supp.image Y)),
    negMulLogIdentity_2 ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem unfoldMatrixEq (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.arithmeticOrder fun ω => E (X ω, Y ω)) = ν.arithmeticOrder fun ω => E (X' ω, Y' ω)) :
    μ.suppInProof X Y = ν.suppInProof X' Y' := by
  unfold matrixInProof_18.suppInProof
  rw [subsetUnionLeftSuppEq μ ν _ _ fun E => h E, subsetUnionLeftSuppEq μ ν Y Y' fun E => h fun p => E p.2]

theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (matrixInProof_18.iocLeB s).arithmeticOrder E = #(s.filter E) / #s := by
  simp [matrixInProof_18.arithmeticOrder, matrixInProof_18.iocLeB, div_eq_mul_inv]

theorem matrixEqFilter_2 (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((matrixInProof_18.iocLeB A).inlMemInr (matrixInProof_18.iocLeB B)).arithmeticOrder E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [matrixInProof_18.arithmeticOrder, matrixInProof_18.inlMemInr, matrixInProof_18.iocLeB, div_eq_mul_inv, mul_comm]

theorem matrixIdentity_564 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierInProof_26) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => E (ω.1, ω.2.1)) = ((matrixInProof_18.iocLeB A).inlMemInr (matrixInProof_18.iocLeB B)).arithmeticOrder E := by
  rw [matrixEqFilter, matrixEqFilter_2]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hC0Impl : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ hC0Impl]

theorem unfoldMatrixGt_3 {γ : Type} (μ : matrixInProof_18 Ω) (W : Ω → γ) (hμ : μ.SuppCondition) (E : Ω → Prop) :
    ((μ.mvPolynomialIffAeval_2 W).arithmeticOrder fun x => E x.1) = μ.arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.arithmeticOrder fun ω => W ω = W ω₁ with hSpanIdentity
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [hSpanIdentity, matrixInProof_18.arithmeticOrder, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.arithmeticOrder (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [hSpanIdentity]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem unfoldMatrixGt_5 {γ : Type} (μ : matrixInProof_18 Ω) (W : Ω → γ) (hμ : μ.SuppCondition) (E : Ω → Prop) :
    ((μ.mvPolynomialIffAeval_2 W).arithmeticOrder fun x => E x.2) = μ.arithmeticOrder E := by
  rw [← unfoldMatrixGt_3 μ W hμ E]
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end Corollaries.SumProduct.SndSwapFstSwapTheory
