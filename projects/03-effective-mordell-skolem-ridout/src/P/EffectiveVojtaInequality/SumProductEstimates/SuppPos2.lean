module
public import P.EffectiveVojtaInequality.SumProductEstimates.LogBound2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumPropEqIffIffTheory_2
open Finset Real SuppLamTheory
open scoped Classical

private lemma unfoldMatrixLe_2 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma valueNonneg_44 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem suppPos (bGt : MatrixLogCondition) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : matrixInProof_18 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.SuppCondition →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.arithmeticOrder (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.arithmeticOrder (fun ω => A (c ω) (Z ω)) * μ.arithmeticOrder (fun ω => B (V ω))) →
    μ.SuppCondition_2 W (fun ω => (c ω, Z ω + V ω)) →
    μ.arithmeticOrder (fun ω => V ω < 0) ≤ θ → μ.arithmeticOrder (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.suppInProof (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) *
        logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) +
        μ.arithmeticOrder (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, hLe_81, hW⟩ := NegMulLogZeroDivSqrtTheory.logPos_6 ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetImpl hneg hpos η hη
  set w := μ.arithmeticOrder (fun ω => 0 < V ω) with algebraMapInProof_188
  have hw0 : 0 ≤ w := valueNonneg_44 μ hμ _
  have hM : ∀ l, 0 ≤ μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l) ∧
      μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (valueNonneg_44 μ hμ _) (valueNonneg_44 μ hμ _), div_le_one_of_le₀ ?_ (valueNonneg_44 μ hμ _)⟩
    exact unfoldMatrixLe_2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q ht0Impl ht1Impl hq0Impl hq1Impl hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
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
  have hExpBound_9 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppIdentity μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold matrixInProof_18.arithmeticOrder
    simpa using hμ.2
  have mapsToIdentity : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.arithmeticOrder fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.arithmeticOrder (fun ω => c ω = l) * (3 * ε / 256 * (logInProof_22
        (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.arithmeticOrder (fun ω => c ω = l) with hm
    set A := μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) with toFinsetInProof_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := valueNonneg_44 μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) (valueNonneg_44 μ hμ _)
      · rw [lmulCharpoly_5]; field_simp
    have hLogLePow_11 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [hLogLePow_11, hQF]
    have e1 : (μ.arithmeticOrder fun ω => x ω ∧ Y ω = (True, l)) ≤ A := unfoldMatrixLe_2 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (hExpBound_9 _).mp h.1⟩
    have e2 : (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [algebraMapInProof_188, ← this]
      refine unfoldMatrixLe_2 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (hExpBound_9 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((hExpBound_9 _).mpr h')
      omega
    have e3Impl : (μ.arithmeticOrder fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.arithmeticOrder (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := unfoldMatrixLe_2 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (hExpBound_9 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((hExpBound_9 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.arithmeticOrder (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (valueNonneg_44 μ hμ _)
    have e4 : (μ.arithmeticOrder fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have n2Impl := hnl (False, l)
    rw [hLogLePow_11] at n1
    rw [hQF] at n2Impl
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have f3Impl := mul_le_mul_of_nonneg_right e3Impl n2Impl.1
    have f4 := mul_le_mul_of_nonneg_right e4 n2Impl.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← toFinsetInProof_2, ← hm, ← lmulCharpoly_5] at hb
    have hP0 : 0 ≤ P := div_nonneg (valueNonneg_44 μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := n2Impl.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 f3Impl
    nlinarith
  calc μ.suppInProof x W ≤ _ := step1Impl.trans step2Impl
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) * (3 * ε / 256 * (logInProof_22
        (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum mapsToIdentity
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries.SumProduct.SumPropEqIffIffTheory_2
