import Mathlib

open Equiv Equiv.Perm Function

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem zXCondition_6 {σ : Perm V} {R : V → V → Prop} (hr : ∀ u, R u u)
    (ht : ∀ a b c, R a b → R b c → R a c) (hs : ∀ u, R u (σ u)) {u w : V} (h : SameCycle σ u w) : R u w := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using hr u
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ht _ _ _ ih (hs _)

omit [DecidableEq V] in
private theorem minimalPeriodPos (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

omit [Fintype V] [DecidableEq V] in
private theorem sameCycleInProof (τ : Perm V) (v : V) (n : ℕ) : SameCycle τ v (τ^[n] v) :=
  ⟨n, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

omit [DecidableEq V] in
private theorem sameCycleIffMinimalPeriod (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (minimalPeriodPos τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact sameCycleInProof τ v j

noncomputable def cardQuotient (τ : Perm V) : ℕ := Nat.card (Quotient (SameCycle.setoid τ))

omit [DecidableEq V] in
theorem cardEqCardQuotient (τ : Perm V) : Nat.card (Quot fun v w => τ v = w) = cardQuotient τ := by
  unfold cardQuotient
  have hb : ∀ a b : V, SameCycle τ a b → Quot.mk (fun v w => τ v = w) a = Quot.mk _ b := by
    intro a b h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [ih, pow_succ', Perm.mul_apply]; exact Quot.sound rfl
  refine Nat.card_congr
    { toFun := Quot.lift (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) fun a b h =>
        Quotient.sound ⟨1, by simp [← h]⟩
      invFun := Quotient.lift (Quot.mk _) hb
      left_inv := fun q => by induction q using Quot.ind; rfl
      right_inv := fun q => by induction q using Quotient.ind; rfl }

omit [DecidableEq V] in
theorem cardQuotientEqCard : cardQuotient (1 : Perm V) = Fintype.card V := by
  unfold cardQuotient
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := Quotient.lift id fun a b h => sameCycle_one.1 h
      invFun := fun v => ⟦v⟧
      left_inv := fun q => by induction q using Quotient.ind; rfl
      right_inv := fun v => rfl }

theorem sameCycleSwap_2 {τ : Perm V} {x y : V} (h : ¬SameCycle τ x y) : SameCycle (swap x y * τ) x y := by
  set p := minimalPeriod τ y
  have hp := minimalPeriodPos τ y
  have key : ∀ k < p, (swap x y * τ)^[k] y = τ^[k] y := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Perm.mul_apply, ← Function.iterate_succ_apply' τ]
      apply swap_apply_of_ne_of_ne
      · intro hx; exact h (hx ▸ sameCycleInProof τ y (k + 1)).symm
      · intro hy
        exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) hk hy
  have hend : (swap x y * τ)^[p] y = x := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hy : τ^[q + 1] y = y := hq ▸ iterate_minimalPeriod
    rw [hq, Function.iterate_succ_apply', key q (by omega), Perm.mul_apply, ← Function.iterate_succ_apply' τ,
      Nat.succ_eq_add_one, hy, swap_apply_right]
  exact (hend ▸ sameCycleInProof _ y p).symm

theorem sameCycleSwap {τ : Perm V} {x y : V} (h : ¬SameCycle τ x y) {u w : V} (huw : SameCycle τ u w) :
    SameCycle (swap x y * τ) u w := by
  have hxy := sameCycleSwap_2 h
  refine zXCondition_6 (fun u => SameCycle.refl _ u) (fun _ _ _ h1 h2 => h1.trans h2) (fun u => ?_) huw
  have h1 : SameCycle (swap x y * τ) u ((swap x y * τ) u) := ⟨1, by simp⟩
  rw [Perm.mul_apply] at h1
  by_cases hx : τ u = x
  · rw [hx, swap_apply_left] at h1; rw [hx]; exact h1.trans hxy.symm
  by_cases hy : τ u = y
  · rw [hy, swap_apply_right] at h1; rw [hy]; exact h1.trans hxy
  rwa [swap_apply_of_ne_of_ne hx hy] at h1

theorem notSameCycleSwap {τ : Perm V} {x y : V} (hxy : x ≠ y) (h : SameCycle τ x y) :
    ¬SameCycle (swap x y * τ) x y := by
  obtain ⟨m, hm, rfl⟩ := (sameCycleIffMinimalPeriod τ x y).1 h
  have hm0 : m ≠ 0 := by rintro rfl; exact hxy rfl
  have inj := iterate_injOn_Iio_minimalPeriod (f := τ) (x := x)
  intro hs
  have := zXCondition_6 (σ := swap x (τ^[m] x) * τ) (R := fun u w => (∃ k < m, τ^[k] x = u) → ∃ k < m, τ^[k] x = w)
    (fun _ h => h) (fun _ _ _ h1 h2 hu => h2 (h1 hu)) (fun u => ?_) hs ⟨0, by omega, rfl⟩
  · obtain ⟨k, hk, injRingHom⟩ := this
    exact absurd (inj (by simp; omega) (by simp; omega) injRingHom) (by omega)
  · rintro ⟨k, hk, rfl⟩
    rw [Perm.mul_apply, ← Function.iterate_succ_apply' τ, Nat.succ_eq_add_one]
    by_cases injRingHom : k + 1 = m
    · exact ⟨0, by omega, by rw [injRingHom, swap_apply_right]; rfl⟩
    · refine ⟨k + 1, by omega, (swap_apply_of_ne_of_ne ?_ ?_).symm⟩
      · intro e
        have := inj (show k + 1 ∈ Set.Iio (minimalPeriod τ x) by simp; omega)
          (show 0 ∈ Set.Iio (minimalPeriod τ x) by simp; omega) (by simpa using e)
        omega
      · intro e
        exact injRingHom (inj (by simp; omega) (by simp; omega) e)

theorem cardQuotientIdentity {τ : Perm V} {x y : V} (h : ¬SameCycle τ x y) :
    cardQuotient (swap x y * τ) + 1 = cardQuotient τ := by
  classical
  set σ := swap x y * τ
  have hxy := sameCycleSwap_2 h
  let B : V → Prop := fun u => SameCycle τ u x ∨ SameCycle τ u y
  have hB : ∀ {u w}, SameCycle τ u w → (B u ↔ B w) := fun huw =>
    ⟨fun hu => hu.imp (huw.symm.trans ·) (huw.symm.trans ·), fun hw => hw.imp (huw.trans ·) (huw.trans ·)⟩
  have back : ∀ {u w}, SameCycle σ u w → SameCycle τ u w ∨ (B u ∧ B w) := by
    intro u w huw
    refine zXCondition_6 (R := fun u w => SameCycle τ u w ∨ (B u ∧ B w)) (fun u => Or.inl (SameCycle.refl _ u))
      (fun a b c h1 h2 => ?_) (fun u => ?_) huw
    · rcases h1 with h1 | ⟨ha, hb⟩ <;> rcases h2 with h2 | ⟨hb', hc⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨(hB h1).2 hb', hc⟩
      · exact Or.inr ⟨ha, (hB h2).1 hb⟩
      · exact Or.inr ⟨ha, hc⟩
    · have hu : SameCycle τ u (τ u) := ⟨1, by simp⟩
      show SameCycle τ u (swap x y (τ u)) ∨ (B u ∧ B (swap x y (τ u)))
      by_cases hx : τ u = x
      · rw [hx, swap_apply_left]; exact Or.inr ⟨Or.inl (hx ▸ hu), Or.inr (SameCycle.refl _ _)⟩
      by_cases hy : τ u = y
      · rw [hy, swap_apply_right]; exact Or.inr ⟨Or.inr (hy ▸ hu), Or.inl (SameCycle.refl _ _)⟩
      rw [swap_apply_of_ne_of_ne hx hy]; exact Or.inl hu
  let G : Quotient (SameCycle.setoid τ) → Option (Quotient (SameCycle.setoid σ)) :=
    Quotient.lift (fun u => if SameCycle τ u y then none else some ⟦u⟧) fun a b hab => by
      have hab' : SameCycle τ a b := hab
      by_cases ha : SameCycle τ a y
      · simp only [ha, hab'.symm.trans ha, ↓reduceIte]
      · have hb : ¬SameCycle τ b y := fun hb => ha (hab'.trans hb)
        simp only [ha, hb, ↓reduceIte]
        exact congrArg some (Quotient.sound (sameCycleSwap h hab'))
  have hG : Function.Bijective G := by
    constructor
    · intro q r hqr
      induction q using Quotient.ind with | _ a => ?_
      induction r using Quotient.ind with | _ b => ?_
      simp only [G, Quotient.lift_mk] at hqr
      apply Quotient.sound
      show SameCycle τ a b
      by_cases ha : SameCycle τ a y <;> by_cases hb : SameCycle τ b y <;> simp [ha, hb] at hqr
      · exact ha.trans hb.symm
      · rcases back (Quotient.exact hqr) with hab | ⟨ha', hb'⟩
        · exact hab
        · exact (ha'.resolve_right ha).trans (hb'.resolve_right hb).symm
    · intro o
      rcases o with _ | r
      · exact ⟨⟦y⟧, by simp [G, SameCycle.refl]⟩
      · induction r using Quotient.ind with | _ b => ?_
        by_cases hb : SameCycle τ b y
        · refine ⟨⟦x⟧, ?_⟩
          simp only [G, Quotient.lift_mk, h, ↓reduceIte]
          exact congrArg some (Quotient.sound (hxy.trans (sameCycleSwap h hb).symm))
        · exact ⟨⟦b⟧, by simp [G, hb]⟩
  unfold cardQuotient
  rw [Nat.card_congr (Equiv.ofBijective G hG), Finite.card_option]

theorem sumEqCardQuotient (τ : Perm V) (f : V → ℤ) (c : ℤ)
    (h : ∀ v, ∑ j ∈ Finset.range (minimalPeriod τ v), f (τ^[j] v) = c) : ∑ v, f v = c * cardQuotient τ := by
  classical
  unfold cardQuotient
  rw [Nat.card_eq_fintype_card, ← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  have hq : ∀ q : Quotient (SameCycle.setoid τ),
      ∑ v ∈ Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q), f v = c := by
    intro q
    have hsetImpl : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
        (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      rw [← (sameCycleIffMinimalPeriod τ q.out v)]
      conv_lhs => rw [← Quotient.out_eq q]
      rw [Quotient.eq]
      exact ⟨fun hvImpl => hvImpl.symm, fun hvImpl => hvImpl.symm⟩
    rw [hsetImpl, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
      (by simpa using hb) e]
    exact h _
  simp [hq, mul_comm]

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory
