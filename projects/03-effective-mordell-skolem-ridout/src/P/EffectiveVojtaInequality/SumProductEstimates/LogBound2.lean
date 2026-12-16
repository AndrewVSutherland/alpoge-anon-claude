module
public import P.EffectiveVojtaInequality.SumProductEstimates.MulBound
public import P.EffectiveVojtaInequality.SumProductEstimates.LogPos

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.FilterFilterSumFiberwiseOfMapsToTheory
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem suppBound (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.suppInProof B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold matrixInProof_18.suppInProof
  rw [ConcaveOnIdConcaveOnTheory.suppIdentity_4]
  unfold matrixInProof_18.existsNeZeroInjective
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := ConcaveOnIdConcaveOnTheory.addIdentity_137 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.arithmeticOrder fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact NegMulLogZeroDivSqrtTheory.negMulLogLeLog_2 ha hb (hq y).1 (hq y).2

theorem suppIdentity_20 (μ : matrixInProof_18 Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.arithmeticOrder fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold matrixInProof_18.arithmeticOrder
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem logBound_501 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.suppInProof B Y ≤ μ.suppInProof_3 fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (suppBound μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, suppIdentity_20 μ B Y (fun y => -Real.log (q y)),
    suppIdentity_20 μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold matrixInProof_18.suppInProof_3
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end Corollaries.SumProduct.FilterFilterSumFiberwiseOfMapsToTheory
