module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AndFalseSumNbijTheory
open Finset
open scoped Classical

variable {Ω₁ Ω₂ carrierInProof_26 γ : Type}

theorem matrixEqFilter_3 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierInProof_26) (W : Ω₁ × Ω₂ → γ)
    (f : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26) → ℝ) :
    ∑ x ∈ ((matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1)).supp, f x =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) := by
  have hr : (∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c'))) =
      ∑ y ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2) ×ˢ (C ×ˢ C),
        f ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2)) := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => by rw [sum_product]
  rw [hr]
  refine sum_nbij' (fun x => (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1)), (x.1.2.2, x.2.2.2)))
    (fun y => ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro x hx
    simp only [matrixInProof_18.mvPolynomialIffAeval_2, matrixInProof_18.iocLeB, mem_filter, mem_product] at hx ⊢
    tauto
  · intro y hy
    simp only [matrixInProof_18.mvPolynomialIffAeval_2, matrixInProof_18.iocLeB, mem_filter, mem_product] at hy ⊢
    tauto

theorem matrixBound_186 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierInProof_26) (W : Ω₁ × Ω₂ → γ)
    (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop) (H : Ω₁ → carrierInProof_26 → Prop) (good : Ω₁ → Prop)
    (hgood : ∀ a, good a → (#C : ℝ) ≤ 2 * #(C.filter (H a))) :
    ((matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1)).arithmeticOrder
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1)).arithmeticOrder
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  set ν := (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1) with hν
  set wt : Ω₁ × Ω₂ → ℝ := fun p => (1 / #(A ×ˢ B ×ˢ C) * (1 / #(A ×ˢ B ×ˢ C))) /
    (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => W (ω.1, ω.2.1) = W p) with hwt
  have hValueNonneg_64 : ∀ p, 0 ≤ wt p := fun p => div_nonneg (by positivity)
    (sum_nonneg fun _ _ => by simp only [matrixInProof_18.iocLeB]; positivity)
  have hw : ∀ x, ν.w x = wt (x.1.1, x.1.2.1) := fun x => rfl
  have hIsProbabilityMeasureEqUnfold : ∀ E : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26) → Prop, ν.arithmeticOrder E =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        if E ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) then wt p.1 else 0 := by
    intro E
    rw [matrixInProof_18.arithmeticOrder, sum_filter, hν, matrixEqFilter_3]
    rfl
  rw [hIsProbabilityMeasureEqUnfold, hIsProbabilityMeasureEqUnfold, mul_sum]
  refine sum_le_sum fun p _ => ?_
  dsimp only
  by_cases hG : G p.1.1 p.1.2 p.2.1 p.2.2
  · by_cases hg : good p.1.1
    · simp only [hG, hg, true_and, and_self, ite_true, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      have := hgood _ hg
      have h0 := hValueNonneg_64 p.1
      have hc : (0 : ℝ) ≤ #C := by positivity
      nlinarith [mul_nonneg hc h0]
    · simp only [hG, hg, and_false, ite_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [hValueNonneg_64])
  · simp [hG]

end Corollaries.SumProduct.AndFalseSumNbijTheory
