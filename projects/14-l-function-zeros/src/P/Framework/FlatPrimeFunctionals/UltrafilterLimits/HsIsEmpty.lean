module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.HaCastNeZeroEq
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open HsNeIffTheory ArbitraryCatTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem LocalImpl.move {x : PartitionPath BinaryIndex} (hx : LocalImpl I E x) {g : Equiv.Perm (SampleSpace BinaryIndex)}
    (hg : Renaming g I) :
    LocalImpl I E (x.move g) :=
  localMove hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem cardBound_173 {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → sSupInl φ s' I j ≤ sSupInl φ s I j + c) :
    cardSSup φ s' I j L ≤ cardSSup φ s I j L + Fintype.card ρ * c := by
  unfold cardSSup
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [sSupInl] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem isEmptyOrNonemptyEq {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → sSupInl φ s' I j = sSupInl φ s I j) :
    cardSSup φ s' I j L = cardSSup φ s I j L := by
  unfold cardSSup
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem cardIdentity_80 [Nonempty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (L : ℝ) :
    sSupInl φ s I j =
    cardSSup φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j) := by
  rw [cardSSup, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FlatVleftIntegralUltrafilterData F I E)

private theorem FlatVleftIntegralUltrafilterData.valueEqZero_641 [IsEmpty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    Φ.q s = 0 :=
  aEqB_28 (Φ.tendstoGtUltrafilter hs) tendsto_const_nhds (.of_forall fun _ => by simp [cardSSup])

private theorem FlatVleftIntegralUltrafilterData.addIdentity_542 {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.directSum s') = Φ.q s + Φ.q s' := by
  have hss := isAdmissibleInProof_3 hs hs'
  rcases h with hρ | hρ
  · have hvImpl : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.valueEqZero_641 hs, zero_add]
    refine aEqB_28 (Φ.tendstoGtUltrafilter hss) (Φ.tendstoGtUltrafilter hs') ?_
    filter_upwards [valuePos_37 #I] with p hp
    refine isEmptyOrNonemptyEq (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← castEqInrInjectiveEq _ s (valueNeZero_123 hs') hp.2, ← hvImpl]
    rfl
  · have hvImpl : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.valueEqZero_641 hs', add_zero]
    refine aEqB_28 (Φ.tendstoGtUltrafilter hss) (Φ.tendstoGtUltrafilter hs) ?_
    filter_upwards [valuePos_37 #I] with p hp
    refine isEmptyOrNonemptyEq (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← castEqInlInjectiveEq _ s' (valueNeZero_123 hs) hp.2, ← hvImpl]
    rfl

end aux

namespace FlatVleftIntegralUltrafilterData
variable (Φ : FlatVleftIntegralUltrafilterData F I E)

theorem hsCard : MatrixIsAdmissibleCondition I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' hvImpl hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.valueEqZero_641 hs', Φ.valueEqZero_641 hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := mulBoundInProof_80 Φ (ePosInProof_3 hs)
  refine aLeB_16 (Φ.tendstoGtUltrafilter hs') (Φ.tendstoGtUltrafilter hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [valuePos_37 #I] with n hp
  have := cardBound_173 (L := n.1) hc fun _ =>
    logBound_144 (Φ.Φ n) p q hvImpl hq (valueNeZero_123 hs) (valueNeZero_123 hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem hsLeOfTendstoOfTendsto : MatrixIsAdmissibleCondition_2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine aLeB_16 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs')) (Φ.tendstoGtUltrafilter hb) 0 0 ?_
  filter_upwards [valuePos_37 #I] with p hp
  have := cardBound_173 (c := 0) (L := p.1) rfl fun _ =>
    (inlInrSumSumTypeLe (Φ.Φ p) s u s' (valueNeZero_123 (isAdmissibleInProof_3 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem hsMove : EquivPermCondition_6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.mapLabels (PartitionPath.move g)).IsAdmissible (LocalImpl I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine aEqB_28 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hm hs')) (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs')) ?_
  filter_upwards [valuePos_37 #I] with p hp
  refine isEmptyOrNonemptyEq rfl fun hn => moveIdentity_21 _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (valueNeZero_123 hs), .inr (valueNeZero_123 hs')]

theorem matrixGt_4 : IsAdmissibleLocalCondition_3 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.addIdentity_542 hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with hLamBound_4 | hLamBound_4
  · exact (Φ.addIdentity_542 hs hs' (.inr hLamBound_4)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := addBound_218 Φ (ePosInProof_3 hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine aLeB_16 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs'))
    ((Φ.tendstoGtUltrafilter hs).add (Φ.tendstoGtUltrafilter hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [valuePos_37 #I, hK, hK', tendstoGtFilter.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨monicInProof_37, conjInProof⟩ := hC p hp.1
  have hexpImpl :=
    expBound_66 (Φ.Φ p) (valueNeZero_123 hs) (valueNeZero_123 hs') hp.2 (hL.trans_le monicInProof_37)
  rw [cardIdentity_80 _ s _ p.1, cardIdentity_80 _ s' _ p.1] at hexpImpl
  have key := logBound_178 hL monicInProof_37 hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) hexpImpl
  dsimp only [sSupInl] at key
  rw [cardSSup, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 conjInProof)]

theorem leAntisymmMatrixGt : IsAdmissibleLocalCondition_4 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.matrixGt_4 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.addIdentity_542 hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := addBound_218 Φ (ePosInProof_3 hs)
  refine aLeB_16 ((Φ.tendstoGtUltrafilter hs).const_mul 2) (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs)) 0 0 ?_
  filter_upwards [valuePos_37 #I] with p hp
  have hd := univIdentity_17 (Φ.Φ p) (valueNeZero_123 hs) hp.2
  rw [univIdentity_21 Φ hp.1] at hd
  dsimp only [sSupInl] at hd
  rw [cardSSup, cardSSup, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem hsMono {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : IsAdmissibleLocalCondition_5 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine aEqB_28 (Φ.tendstoGtUltrafilter hs') (Φ.tendstoGtUltrafilter hs) ?_
  filter_upwards [valuePos_37 #I] with p hp
  refine isEmptyOrNonemptyEq rfl fun _ => haCastNeZeroEq _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (valueNeZero_123 hs) (valueNeZero_123 hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end FlatVleftIntegralUltrafilterData
end ArithmeticProofFramework.FlatRealization
