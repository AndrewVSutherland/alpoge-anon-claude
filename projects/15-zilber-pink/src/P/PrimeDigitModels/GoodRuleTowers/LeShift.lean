module

public import P.PrimeDigitModels.GoodRuleTowers.SpanHj

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction

section IsCMCondition

variable {ι : Type} {n : ℕ}

def computableGtTail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem addEqRel (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    computableGtTail (A + B) l m = computableGtTail A l m + computableGtTail B l m := by
  simp only [computableGtTail, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem iteEqLeftSingleLeSumLe (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ computableGtTail A l m := by
  simpa [h, computableGtTail] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem valueEqZero_370 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : computableGtTail A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem singleIdentity_58 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computableGtTail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computableGtTail, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem sizeStrongInductionOn (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computableGtTail A l (m + i) ≤ computableGtTail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((addEqRel _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (iteEqLeftSingleLeSumLe A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (valueEqZero_370 (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, sAImpl, hMinLeLeft⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, sBImpl, hMinLeRight⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (hMinLeLeft e hk) sBImpl
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt sAImpl (hMinLeRight e hB)
  have hm := h l' m
  rw [eA, eB, addEqRel, addEqRel, singleIdentity_58, singleIdentity_58] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [valueEqZero_370 fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end IsCMCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def LeShift (κ : ZMod (p ^ n)) (x y : PrimePowerFiltrationRule W n) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem updateGt {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : IsUniformLocal (pairVariables (fun ω => β * E ω + κ * E' ω) E') :=
  hE.mvPolynomialDvdAeval fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem addGt_4 {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (κ : ZMod (p ^ n)) :
    IsUniformLocal (pairVariables (fun ω => E ω + κ * E' ω) E') :=
  hE.addGt fun c => κ * c

theorem LeShift.smul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltrationRule W n} (h : LeShift κ x y) (t : ℝ≥0) :
    LeShift κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← boxIdentity, ← boxIdentity, h E E' hE]

theorem LeShift.mul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltrationRule W n} (h : LeShift κ x y) (χ : ZMod (p ^ n)) :
    LeShift (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, LeShift (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (addGt_4 hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem LeShift.congr {κ : ZMod (p ^ n)} {x y x' y' : PrimePowerFiltrationRule W n} (h : LeShift κ x y)
    (hx : ∀ E, IsUniformLocal E → x' E = x E) (hy : ∀ E, IsUniformLocal E → y' E = y E) :
    LeShift κ x' y' := fun E E' hE => by
  rw [hx _ (addGt_4 hE κ).computableGt, hx _ hE.computableGt, hy _ hE.snd]; exact h E E' hE

theorem submoduleIff_11 {x y : PrimePowerFiltrationRule W n} : LeShift 1 x y ↔ Le x y := by simp only [LeShift, Le, one_mul]

theorem submoduleZMod_90 {l : ℝ} (T : SubReadSurjReadData D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with hjj | hjj
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (submoduleIff_11.2 (T.diffHj j j' hjj hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact LeShift.mul (fun L L' hL => T.hLtInProof_4 j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, SubReadSurjReadData D n η l) (h : ParDisjointSpanSpanData p η Λ)

include h

omit T in
theorem shiftElimEq {T : ∀ l : Λ, SubReadSurjReadData D n η l} {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E'))
    {x x' y y' : W.M.F} (hx : x ∈ coneImpl T E) (hx' : x' ∈ coneImpl T E) (hy : y ∈ coneImpl T E')
    (hy' : y' ∈ coneImpl T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : MixedSampleSpace → ZMod (p ^ n)} (h₀ : IsUniformLocal E₀) {z} (hz : z ∈ coneImpl T E₀) => matrixConditionSubmoduleMatrix h₀ h hz
  exact (distIdentity_2 hE.pEqZero (c hE.computableGt hx).1 (c hE.computableGt hx').1
    (c hE.computableGt ((coneInProof_14 T hE.computableGt h).box _ hx _ hx')).1
    (c hE.computableGt hx).2 (c hE.computableGt hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem submoduleZMod_70 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, computableGtTail A l (m + i) ≤ computableGtTail B l m) :
    LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (spanUniv_10 T A) (spanUniv_10 T B) := by
  refine sizeStrongInductionOn (i : ℕ)
    (P := fun A B => LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (spanUniv_10 T A) (spanUniv_10 T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := addGt_4 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [addIdentity_7 T h1.computableGt h, addIdentity_7 T hE.snd h, addIdentity_7 T hE.computableGt h,
      shiftElimEq h h1 (addMemIcc T _ A) (addMemIcc T _ A') (addMemIcc T _ B) (addMemIcc T _ B'),
      hA E E' hE, hA' E E' hE,
      ← shiftElimEq h hE (addMemIcc T _ A) (addMemIcc T _ A') (addMemIcc T _ B) (addMemIcc T _ B')]
  · intro B E E' _; rw [combEqZero, combEqZero]
  · intro l j t hj E E' _
    rw [spanIdentityEqOrNeEq T _ (E' := E) fun l' j' hNeInProof ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact hNeInProof (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((submoduleZMod_90 (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [finsuppIdentity_3 T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [finsuppIdentity_3 T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem spanUniv_22 (a : Λ × Fin n → ℝ≥0) : Le (spanUniv_10 T a) (spanUniv_10 T a) :=
  submoduleIff_11.1 (by simpa using submoduleZMod_70 T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def flatInProof_6 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem spanUnivGt (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (spanUniv_10 T a) fun E => ϱ • entropyFiltration W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, combEqZero]
  have hL : Le (spanUniv_10 T a) (spanUniv_10 T (flatInProof_6 Λ (k + 1) ϱ)) := submoduleIff_11.1 (by
    simpa using submoduleZMod_70 T h 0 1 (A := a) (B := flatInProof_6 Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [flatInProof_6] using iteEqLeftSingleLeSumLe (flatInProof_6 Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [valueEqZero_370 fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have hE1 : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := hE.addGt fun c => c
  have K := coneInProof_14 T hE.snd h
  have hc : spanUniv_10 T (flatInProof_6 Λ (k + 1) ϱ) E' = boxSum Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show boxSum Finset.univ
      (fun q : Λ × Fin (k + 1) => flatInProof_6 Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.spanIdentity_19 ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (submoduleMatrix_51 T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (spanIdentity fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [flatInProof_6, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • entropyFiltration W E' = spanUniv_10 T (flatInProof_6 Λ (k + 1) ϱ) E' ⊞₂ ϱ • spanRangeIndicatorBase_2 D (k + 1) η Λ E' := by
    rw [hc, ← spanIdentity_56 T hE.snd h, boxIdentity, spanIdentity_3]
  have hr : ϱ • spanRangeIndicatorBase_2 D (k + 1) η Λ E' ∈ coneImpl T E' := K.smul _ _ ⟨_, .gen .sumMemSubmodule_2⟩
  have b1Impl := shiftElimEq h hE1 (addMemIcc T _ a) (coneInProof_14 T hE1.computableGt h).zero
    (addMemIcc T E' (flatInProof_6 Λ (k + 1) ϱ)) hr
  have b2Impl := shiftElimEq h hE (addMemIcc T _ a) (coneInProof_14 T hE.computableGt h).zero
    (addMemIcc T E' (flatInProof_6 Λ (k + 1) ϱ)) hr
  simp only [boxEqTop, xIdentity] at b1Impl b2Impl
  beta_reduce; rw [hF, b1Impl, hL E E' hE, ← b2Impl]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
