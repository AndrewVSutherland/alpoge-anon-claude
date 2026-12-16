module
public import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction2

@[expose] public section

namespace Arithmetic.V.SharpForm
open Fintype (card)

private theorem goodEqFilter {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem cardLeFilter_2 {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (hgood : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have hlowImpl : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) hgood
  have hAddBound_17 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [goodEqFilter] at hlowImpl
  rw [Nat.mul_comm] at hlowImpl
  exact absurd hAddBound_17 (not_lt.mpr hlowImpl)

theorem goodCardEqZero : GoodCardCondition := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS hgood
    classical
    obtain ⟨a, ha⟩ := cardLeFilter_2 S good hgood
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have hFilterEqBy_5 : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, hGood_2, h𝓕⟩ := ih _ good hFilterEqBy_5
      fun d hd => hgood d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases sumBound : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, sumBound⟩
    · obtain ⟨b, hb, hbdImpl⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, sumBound⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, hbdImpl⟩

end Arithmetic.V.SharpForm
