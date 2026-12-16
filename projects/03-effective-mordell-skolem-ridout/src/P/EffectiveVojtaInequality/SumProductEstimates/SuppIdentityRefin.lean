module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical

namespace matrixInProof_18
variable {Ω α β γ : Type}

private def arithmeticOrder_15 (μ : matrixInProof_18 Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.arithmeticOrder fun ω' => X ω' = X ω

private lemma suppIdentity_19 (μ : matrixInProof_18 Ω) (X : Ω → α) (ω : Ω) :
    arithmeticOrder_15 μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold arithmeticOrder_15 arithmeticOrder
  rw [Finset.sum_filter]

private lemma suppIdentity_2 (μ : matrixInProof_18 Ω) (X : Ω → α) :
    μ.existsNeZeroInjective X = ∑ ω ∈ μ.supp, -(μ.w ω * log (arithmeticOrder_15 μ X ω)) := by
  unfold arithmeticOrder_15
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold existsNeZeroInjective
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.arithmeticOrder fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.arithmeticOrder fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, arithmeticOrder, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma singleLeSumMemFilterLe_3 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ arithmeticOrder_15 μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)

private lemma valueNonneg_44 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma sumLeSumOfSubsetOfNonnegMemFilterLe (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {X : Ω → α} {Y : Ω → β}
    (h : μ.SuppCondition_2 Y X) {ω : Ω} (hω : ω ∈ μ.supp) : arithmeticOrder_15 μ Y ω ≤ arithmeticOrder_15 μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hScIdentity_4 => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hScIdentity_4
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩

private lemma suppIdentitySumCongrEq (μ : matrixInProof_18 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.existsNeZeroInjective X = μ.existsNeZeroInjective Y := by
  rw [suppIdentity_2, suppIdentity_2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [arithmeticOrder_15, arithmeticOrder]
  rw [Finset.filter_congr fun ω' hScIdentity_4 => h ω hω ω' hScIdentity_4]

private lemma suppIdentity_11 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.arithmeticOrder (fun ω => X ω = x) = 1 := by
  unfold arithmeticOrder
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]

private lemma logBound_543 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) :
    μ.existsNeZeroInjective X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have hNeInProof : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (hNeInProof.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.arithmeticOrder fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (valueNonneg_44 μ hμ _))
  have hs : ∑ x ∈ t, μ.arithmeticOrder (fun ω => X ω = x) = 1 := suppIdentity_11 μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold existsNeZeroInjective
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this

private lemma valueNonneg_372 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.suppInProof X Y := by
  rw [suppInProof, suppIdentity_2, suppIdentity_2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω ≤ arithmeticOrder_15 μ Y ω :=
    sumLeSumOfSubsetOfNonnegMemFilterLe μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith

private lemma suppIdentity_12 (μ : matrixInProof_18 Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / arithmeticOrder_15 μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / arithmeticOrder_15 μ X ω =
      μ.w ω / μ.arithmeticOrder fun ω' => X ω' = x := by
    intro ω hω
    unfold arithmeticOrder_15
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.arithmeticOrder fun ω' => X ω' = x)

private lemma suppLeOne (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZImpl : μ.SuppCondition_2 Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have hexpImpl : ∀ ω ∈ μ.supp, μ.w ω * (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [suppIdentity_19 μ (fun ω => (X ω, Y ω)) ω, suppIdentity_19 μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (hZImpl b hb ω hω hz).trans hy.symm
      have hp : arithmeticOrder_15 μ Y ω = arithmeticOrder_15 μ Y a := by unfold arithmeticOrder_15; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((hZImpl ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl hexpImpl, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / arithmeticOrder_15 μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (valueNonneg_44 μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (suppIdentity_12 μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / arithmeticOrder_15 μ Y a * arithmeticOrder_15 μ Y a ≤ μ.w a
        by_cases hp0 : arithmeticOrder_15 μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2

private lemma corollariesSumProductLe (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZImpl : μ.SuppCondition_2 Z Y) : μ.suppInProof X Z ≤ μ.suppInProof X Y := by
  have hT := suppLeOne μ hμ X Y Z hZImpl
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (arithmeticOrder_15 μ Y ω) + log (arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω) -
        log (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω) - log (arithmeticOrder_15 μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ Z hω)
    have p3Impl := h.trans_le (singleLeSumMemFilterLe_3 μ hμ Y hω)
    have primrecGtPair := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω /
      (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul p3Impl.ne' primrecGtPair.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [suppInProof, suppInProof, suppIdentity_2, suppIdentity_2, suppIdentity_2, suppIdentity_2]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith

end matrixInProof_18

open matrixInProof_18 in
theorem suppIdentityRefin : MatrixLogCondition := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.suppInProof X Y ≤ μ.existsNeZeroInjective X := by
    have h := corollariesSumProductLe μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.existsNeZeroInjective (fun ω => (X ω, ())) = μ.existsNeZeroInjective X :=
      suppIdentitySumCongrEq μ fun ω _ ω' _ => by simp
    have e2 : μ.existsNeZeroInjective (fun _ : Ω => ()) = 0 := by
      rw [suppIdentity_2]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : arithmeticOrder_15 μ (fun _ : Ω => ()) ω = 1 := by
        unfold arithmeticOrder_15 arithmeticOrder
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [suppInProof] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨valueNonneg_372 μ hμ X Y, hXY, logBound_543 μ hμ X, corollariesSumProductLe μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [suppInProof, sub_eq_zero]
    refine suppIdentitySumCongrEq μ fun ω hω ω' hScIdentity_4 => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' hScIdentity_4 ω hω e) e
  · have e1 : μ.existsNeZeroInjective (fun ω => ((X ω, Z ω), Y ω)) = μ.existsNeZeroInjective (fun ω => (X ω, (Y ω, Z ω))) :=
      suppIdentitySumCongrEq μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.existsNeZeroInjective (fun ω => (Z ω, Y ω)) = μ.existsNeZeroInjective (fun ω => (Y ω, Z ω)) :=
      suppIdentitySumCongrEq μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [suppInProof, e1, e2]
    ring

end Corollaries.SumProduct
