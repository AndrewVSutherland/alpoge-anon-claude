module
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppBound

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.matrixInProof_18.SumPairSumFiberwiseOfMapsToTheory
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def arithmeticOrder_8 (μ : matrixInProof_18 Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.arithmeticOrder (fun ω => x ω = g ∧ al ω = a) / μ.arithmeticOrder (fun ω => al ω = a)

def suppImage_3 [Nonempty G] (μ : matrixInProof_18 Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => arithmeticOrder_8 μ x al g a) h)
  else Classical.arbitrary G

def filterInProof_10 [Nonempty G] (μ : matrixInProof_18 Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - arithmeticOrder_8 μ x al (suppImage_3 μ x al a) a


theorem sumBound_236 {μ : matrixInProof_18 Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.arithmeticOrder (fun ω => x ω = g ∧ al ω = a) ≤ μ.arithmeticOrder (fun ω => al ω = a) := by
  have hmapImpl : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.arithmeticOrder (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold arithmeticOrder
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to hmapImpl _
    _ ≤ μ.arithmeticOrder (fun ω => al ω = a) := by
        unfold arithmeticOrder
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem suppIdentity_25 (μ : matrixInProof_18 Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.arithmeticOrder E = ∑ a ∈ μ.supp.image al, μ.arithmeticOrder (fun ω => E ω ∧ al ω = a) := by
  have hmapImpl : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold arithmeticOrder
  rw [← Finset.sum_fiberwise_of_maps_to hmapImpl μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem valueNonneg_237 (g : G) (a : α) : 0 ≤ arithmeticOrder_8 μ x al g a ∧ arithmeticOrder_8 μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _) (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _), ?_⟩
  have := sumBound_236 hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _)

omit [Nonempty G] in
theorem sumLeOne_5 (T : Finset G) (a : α) : ∑ g ∈ T, arithmeticOrder_8 μ x al g a ≤ 1 := by
  unfold arithmeticOrder_8
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sumBound_236 hμ.1 x al T a) (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _)

omit [Nonempty G] in
theorem valuePos_148 {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < arithmeticOrder_8 μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (SumProductRightNegMulLogTheory.singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (SumProductRightNegMulLogTheory.singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem filterBound_10 {ω : Ω} (h : ω ∈ μ.supp) :
    arithmeticOrder_8 μ x al (x ω) (al ω) ≤ 1 - filterInProof_10 μ x al (al ω) := by
  have hNeInProof : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold filterInProof_10 suppImage_3
  simp only [hNeInProof, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => arithmeticOrder_8 μ x al g (al ω)) hNeInProof)).2 (x ω)
    (mem_image_of_mem x h)

theorem filterBound_9 {ω : Ω} (hx : x ω ≠ suppImage_3 μ x al (al ω)) :
    arithmeticOrder_8 μ x al (x ω) (al ω) ≤ filterInProof_10 μ x al (al ω) := by
  have := sumLeOne_5 μ hμ x al {x ω, suppImage_3 μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold filterInProof_10
  linarith

theorem suppEqSuppImage (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then filterInProof_10 μ x al (al ω) else 0) =
      μ.arithmeticOrder (fun ω => S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) := by
  rw [SumProductRightNegMulLogTheory.suppIdentity_9 μ al (fun a => if S a then filterInProof_10 μ x al a else 0),
    suppIdentity_25 μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.arithmeticOrder (fun ω => al ω = a) = μ.arithmeticOrder (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) +
        μ.arithmeticOrder (fun ω => (S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) ∧ al ω = a) := by
      unfold arithmeticOrder
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = suppImage_3 μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a)
    have hr := SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) ∧ al ω = a)
    unfold filterInProof_10 arithmeticOrder_8
    rcases eq_or_ne (μ.arithmeticOrder fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.arithmeticOrder (fun ω => al ω = a) * (1 - μ.arithmeticOrder (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) /
          μ.arithmeticOrder (fun ω => al ω = a)) =
          μ.arithmeticOrder (fun ω => al ω = a) - μ.arithmeticOrder (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold arithmeticOrder
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
