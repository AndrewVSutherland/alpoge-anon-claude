import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

section csSupLe

variable {X : Scheme.{u}}

theorem bMemUpperBounds_2 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bddAbove_setOf_le_orderAt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem orderAt_le_maxOrder (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (x : ↥X) :
    orderAt N x ≤ ((maxOrder N : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hBtop : (B : ℕ∞) ≠ ⊤ := by simp
  have hNeInProof : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact hBtop (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hNeInProof
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y := ⟨x, hm.le⟩
  have hle : m ≤ maxOrder N := le_csSup (bddAbove_setOf_le_orderAt N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem maxOrderLeB (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    maxOrder N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (bMemUpperBounds_2 N hB)

theorem exists_orderAt_eq_maxOrder [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, orderAt N x = ((maxOrder N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := bddAbove_setOf_le_orderAt N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have hdefImpl : maxOrder N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, ?_⟩
  rw [hdefImpl]
  refine le_antisymm ?_ hx
  have hordle : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hordle
    simp at hordle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hmemn : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hmemn
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem orderAtLeastLocus_maxOrder_nonempty [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    (orderAtLeastLocus N (maxOrder N)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_orderAt_eq_maxOrder N hB
  exact ⟨x, (mem_orderAtLeastLocus_iff N (maxOrder N) x).mpr hx.ge⟩

theorem maxOrderEqZero [IsEmpty ↥X] (N : X.IdealSheafData) :
    maxOrder N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem orderAt_lt_of_maxOrder_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : maxOrder N < c) (x : ↥X) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((maxOrder N : ℕ) : ℕ∞) := orderAt_le_maxOrder N hB x
  have h2 : ((maxOrder N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem orderAtLeastLocusEqEmpty_5 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : maxOrder N < c) :
    orderAtLeastLocus N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ orderAt N x := (mem_orderAtLeastLocus_iff N c x).mp hx
    exact absurd h1 (not_le.mpr (orderAt_lt_of_maxOrder_lt N hB hc x))
  · intro hx
    exact hx.elim

theorem maxOrder_lt_of_orderAtLeastLocus_eq_empty (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : orderAtLeastLocus N c = ∅) :
    maxOrder N < c := by
  have key : maxOrder N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ orderAt N x) := by
      intro hcon
      have hmem : x ∈ orderAtLeastLocus N c := (mem_orderAtLeastLocus_iff N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end csSupLe

section csSupLe_2

variable {X : Scheme.{u}}

theorem bMemUpperBounds (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bddAbove_setOf_le_orderAt_of_mem (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem orderAt_le_maxOrderOn (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    orderAt N x ≤ ((maxOrderOn N S : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hNeInProof : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hNeInProof
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ orderAt N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ maxOrderOn N S := le_csSup (bddAbove_setOf_le_orderAt_of_mem N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem maxOrderOn_lt_of_forall_lt_2 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    maxOrderOn N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (bMemUpperBounds N hB S)

theorem orderAtEqMaxOrderOn (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, orderAt N x = ((maxOrderOn N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := bddAbove_setOf_le_orderAt_of_mem N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have hdefImpl : maxOrderOn N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [hdefImpl]
  refine le_antisymm ?_ hx
  have hordle : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hordle
    simp at hordle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hmemn : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hmemn
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem maxOrderOnEqZero (N : X.IdealSheafData) :
    maxOrderOn N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem maxOrderOn_lt_of_forall_lt (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, orderAt N x < (c : ℕ∞)) :
    maxOrderOn N S < c := by
  have key : maxOrderOn N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem orderAtStrictBound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : maxOrderOn N S < c) {x : ↥X} (hx : x ∈ S) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((maxOrderOn N S : ℕ) : ℕ∞) :=
    orderAt_le_maxOrderOn N hB S hx
  have h2 : ((maxOrderOn N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem maxOrderOn_eq_zero_iff (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    maxOrderOn N S = 0 ↔ ∀ x ∈ S, orderAt N x = 0 := by
  constructor
  · intro h x hx
    have h1 : orderAt N x ≤ ((maxOrderOn N S : ℕ) : ℕ∞) :=
      orderAt_le_maxOrderOn N hB S hx
    rw [h] at h1
    have h2 : orderAt N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have hubImpl : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have hn0Impl : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast hn0Impl
      omega
    have key : maxOrderOn N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ 0
      exact csSup_le' hubImpl
    omega

end csSupLe_2

section Combination

variable {X : Scheme.{u}}

theorem orderAtLeastLocus_sup (A J : X.IdealSheafData) (c : ℕ) :
    orderAtLeastLocus (A ⊔ J) c = orderAtLeastLocus A c ∩ orderAtLeastLocus J c := by
  ext x
  simp only [Set.mem_inter_iff, mem_orderAtLeastLocus_iff, orderAt_sup, le_min_iff]

theorem orderAt_pow_sup_pow (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * orderAt N x) ((s : ℕ∞) * orderAt I x) := by
  rw [orderAt_sup, orderAt_pow k p, orderAt_pow k p]

theorem orderAtLeastLocus_pow_sup_pow (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    orderAtLeastLocus (N ^ m ⊔ I ^ s) (m * s) = orderAtLeastLocus N s ∩ orderAtLeastLocus I m := by
  rw [orderAtLeastLocus_sup, orderAtLeastLocus_pow_mul k p N hm s, mul_comm m s,
    orderAtLeastLocus_pow_mul k p I hs m]

theorem orderAt_pow_sup_pow_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ orderAtLeastLocus I m, orderAt N x ≤ (s : ℕ∞)) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [orderAt_pow_sup_pow k p N I m s x]
  by_cases hx : x ∈ orderAtLeastLocus I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : orderAt N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * orderAt N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : orderAt I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((mem_orderAtLeastLocus_iff I m x).mpr hc)))
    calc (s : ℕ∞) * orderAt I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem orderAtLeastLocus_pow_sup_pow_eq_empty_iff (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    orderAtLeastLocus (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ orderAtLeastLocus I m, orderAt N x < (s : ℕ∞) := by
  rw [orderAtLeastLocus_pow_sup_pow k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ orderAtLeastLocus N s ∩ orderAtLeastLocus I m :=
      ⟨(mem_orderAtLeastLocus_iff N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((mem_orderAtLeastLocus_iff N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section csSupLe_3

variable {X Y : Scheme.{u}}

theorem orderAtBound_3 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (y : ↥Y) :
    orderAt (N.comap h) y ≤ (B : ℕ∞) := by
  rw [orderAt_comap k p h N y]
  exact hB _

theorem maxOrderBound (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    maxOrder (N.comap h) ≤ maxOrder N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) y} ≤ maxOrder N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [orderAt_comap k p h N y] at hy
  exact le_csSup (bddAbove_setOf_le_orderAt N hB) ⟨h.base y, hy⟩

theorem maxOrderOnBound (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (m : ℕ) :
    maxOrderOn (N.comap h) (orderAtLeastLocus (I.comap h) m)
      ≤ maxOrderOn N (orderAtLeastLocus I m) := by
  show sSup {n : ℕ | ∃ y ∈ orderAtLeastLocus (I.comap h) m, (n : ℕ∞) ≤ orderAt (N.comap h) y}
      ≤ maxOrderOn N (orderAtLeastLocus I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : orderAtLeastLocus (I.comap h) m = ⇑h.base ⁻¹' orderAtLeastLocus I m := orderAtLeastLocusEqBase k p h I m
  have hx : h.base y ∈ orderAtLeastLocus I m := by
    rw [hcs] at hy
    exact hy
  have hordImpl : orderAt (N.comap h) y = orderAt N (h.base y) := orderAt_comap k p h N y
  rw [hordImpl] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ orderAtLeastLocus I m, (n : ℕ∞) ≤ orderAt N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (bddAbove_setOf_le_orderAt_of_mem N hB (orderAtLeastLocus I m)) hmem

theorem image_orderAtLeastLocus_comap_subset (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' orderAtLeastLocus (N.comap h) c ⊆ orderAtLeastLocus N c := by
  rw [orderAtLeastLocusEqBase k p h N c]
  exact Set.image_preimage_subset _ _

theorem baseNotMemOrderAtLeastLocus (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : maxOrder (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ orderAtLeastLocus N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, orderAt (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    orderAtBound_3 k p h N hB z
  have h1 : (c : ℕ∞) ≤ orderAt N (h.base y) := (mem_orderAtLeastLocus_iff N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ orderAt (N.comap h) y := by
    rw [orderAt_comap k p h N y]
    exact h1
  have h3 : c ≤ maxOrder (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) z}
    exact le_csSup (bddAbove_setOf_le_orderAt (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end csSupLe_3

end FunctorialResolution

end
