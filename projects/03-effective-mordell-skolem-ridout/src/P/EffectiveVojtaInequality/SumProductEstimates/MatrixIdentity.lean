module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.DecideEqFalseIffNotNegMulLogMulTheory
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem matrixIdentity_959 (s t : Finset Ω) (htsImpl : t ⊆ s) (Z : Ω → α) (z : α) :
    (matrixInProof_18.iocLeB s).arithmeticOrder (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (matrixInProof_18.iocLeB t).arithmeticOrder fun ω => Z ω = z := by
  rw [SndSwapFstSwapTheory.matrixEqFilter, SndSwapFstSwapTheory.matrixEqFilter]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨htsImpl h.1, h.2, h.1⟩⟩

theorem matrixEqOne_121 (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (matrixInProof_18.iocLeB t).arithmeticOrder (fun ω => Z ω = z) = 1 := by
  simp only [SndSwapFstSwapTheory.matrixEqFilter, ← sum_div]
  have hmapImpl : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmapImpl).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem matrixIdentity_988 (s t : Finset Ω) (htsImpl : t ⊆ s) (Z : Ω → α) :
    (matrixInProof_18.iocLeB s).existsNeZeroInjective (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (matrixInProof_18.iocLeB t).existsNeZeroInjective Z + (#(s \ t) / #s : ℝ) * (matrixInProof_18.iocLeB (s \ t)).existsNeZeroInjective Z +
        (matrixInProof_18.iocLeB s).existsNeZeroInjective (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [SndSwapFstSwapTheory.negMulLogIdentity_2 _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    SndSwapFstSwapTheory.negMulLogIdentity_2 (matrixInProof_18.iocLeB s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((matrixInProof_18.iocLeB s).arithmeticOrder fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (matrixInProof_18.iocLeB t).arithmeticOrder fun ω => Z ω = z := by
    intro z
    rw [← matrixIdentity_959 s t htsImpl Z z]
    unfold matrixInProof_18.arithmeticOrder
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((matrixInProof_18.iocLeB s).arithmeticOrder fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (matrixInProof_18.iocLeB (s \ t)).arithmeticOrder fun ω => Z ω = z := by
    intro z
    rw [← matrixIdentity_959 s (s \ t) hdiff Z z]
    unfold matrixInProof_18.arithmeticOrder
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, matrixInProof_18.iocLeB, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have hIT : ((matrixInProof_18.iocLeB s).arithmeticOrder fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [SndSwapFstSwapTheory.matrixEqFilter]
    simp only [decide_eq_true_eq]
    have hfil : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨htsImpl h, h⟩⟩
    rw [hfil]
  have hENNRealBound : ((matrixInProof_18.iocLeB s).arithmeticOrder fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [SndSwapFstSwapTheory.matrixEqFilter]
    simp only [decide_eq_false_iff_not]
    have hfil : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [hfil]
  have nonnegativeLeMax : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (matrixInProof_18.iocLeB u).arithmeticOrder fun ω => Z ω = z) =
      (#u / #s : ℝ) * (matrixInProof_18.iocLeB u).existsNeZeroInjective Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have hMatrixEqImageSubsetImage : (matrixInProof_18.iocLeB u).supp.image Z ⊆ S := image_subset_image hus
    rw [SndSwapFstSwapTheory.negMulLogIdentity_2 _ _ hMatrixEqImageSubsetImage, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [matrixEqOne_121 u hu Z hMatrixEqImageSubsetImage, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, hIT, hENNRealBound]
  rw [sum_add_distrib, nonnegativeLeMax t htsImpl, nonnegativeLeMax (s \ t) hdiff]
  ring

theorem unfoldMatrixGt_2 {β : Type} (μ : matrixInProof_18 Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.existsNeZeroInjective (fun ω => f (X ω)) = μ.existsNeZeroInjective X := by
  rw [SndSwapFstSwapTheory.negMulLogIdentity_2 μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    SndSwapFstSwapTheory.negMulLogIdentity_2 μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold matrixInProof_18.arithmeticOrder
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem matrixIdentity_789 {β : Type} (s t : Finset Ω) (htsImpl : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (matrixInProof_18.iocLeB s).suppInProof X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (matrixInProof_18.iocLeB t).suppInProof X Y + (#(s \ t) / #s : ℝ) * (matrixInProof_18.iocLeB (s \ t)).suppInProof X Y := by
  unfold matrixInProof_18.suppInProof
  have hassoc : (matrixInProof_18.iocLeB s).existsNeZeroInjective (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (matrixInProof_18.iocLeB s).existsNeZeroInjective (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := unfoldMatrixGt_2 (matrixInProof_18.iocLeB s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [hassoc, matrixIdentity_988 s t htsImpl (fun ω => (X ω, Y ω)), matrixIdentity_988 s t htsImpl Y]
  ring

end Corollaries.SumProduct.DecideEqFalseIffNotNegMulLogMulTheory
