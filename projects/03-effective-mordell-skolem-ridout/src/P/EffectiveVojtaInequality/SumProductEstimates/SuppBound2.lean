module
public import P.EffectiveVojtaInequality.SumProductEstimates.LogBound2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumPropEqIffIffTheory
open Finset Real
open scoped Classical

private lemma unfoldMatrixLe_2 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma valueNonneg_44 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem suppBound_3 (bGt : MatrixLogCondition) {Ω δ γ : Type} (μ : matrixInProof_18 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.SuppCondition) (hdetImpl : μ.SuppCondition_2 W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (ht0Impl : ∀ l, 0 < t l) (ht1Impl : ∀ l, t l < 1) (hq0Impl : ∀ l, 0 < q l) (hq1Impl : ∀ l, q l < 1) :
    μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.arithmeticOrder fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.arithmeticOrder fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.arithmeticOrder fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.arithmeticOrder fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, ht0Impl, ht1Impl, hq0Impl, hq1Impl]
  have hdet' : μ.SuppCondition_2 W Y := by
    intro ω hω ω' hScIdentity_4 h
    have := hdetImpl ω hω ω' hScIdentity_4 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have step1Impl : μ.suppInProof x W ≤ μ.suppInProof x Y := (bGt μ x Y W hμ).2.2.2.1 hdet'
  have step2Impl := FilterFilterSumFiberwiseOfMapsToTheory.suppBound μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.arithmeticOrder fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.arithmeticOrder fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).1) (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.suppInProof x W ≤ _ := step1Impl.trans step2Impl
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have hLogLePow_11 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [hLogLePow_11, hQF]
      have n1 := hnl (True, l)
      have n2Impl := hnl (False, l)
      rw [hLogLePow_11] at n1
      rw [hQF] at n2Impl
      have e1 : (μ.arithmeticOrder fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.arithmeticOrder fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.arithmeticOrder fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have e3Impl : (μ.arithmeticOrder fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.arithmeticOrder fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have e4 : (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.arithmeticOrder fun ω => c ω = l :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have f3Impl := mul_le_mul_of_nonneg_right e3Impl n2Impl.1
      have f4 := mul_le_mul_of_nonneg_right e4 n2Impl.2
      linarith

end Corollaries.SumProduct.SumPropEqIffIffTheory
