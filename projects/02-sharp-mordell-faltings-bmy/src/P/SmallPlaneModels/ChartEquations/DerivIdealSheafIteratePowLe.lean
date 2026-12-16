module
public import P.SmallPlaneModels.SectionLatticeNorms.MulLePow

@[expose] public section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm

structure ProjectiveVarietiesCondition_2 (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  sizeIdentity_2 : ∀ x, size (-x) = size x
  sizeIdentity : ∀ x y, size (x * y) ≤ size x + size y
  sizeLeMax : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace ProjectiveVarietiesCondition_2

attribute [simp] size_zero size_one sizeIdentity_2

variable {R : Type*} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem sizeIdentity_3 (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.sizeLeMax x (-y)

theorem sizeLeN_2 (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.sizeLeMax (n : R) 1
    simp only [size_one] at this
    omega

theorem sizeBound_7 (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.sizeIdentity (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem sizeBound_5 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.sizeLeMax (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem sizeBound_9 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.sizeIdentity (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem sizeLeCard [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.sizeBound_5 fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.sizeBound_9 (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.sizeIdentity (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem sizeLePow : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.bLePow i b)

theorem logBound_2 : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.bLePow i b)

theorem sizeLePow_12 (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [sizeIdentity_2]
  exact hG.up hx le_rfl

theorem add_memInProof (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.sizeLeMax x y
  nlinarith

theorem coordLeWithZero (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.sizeIdentity_3 x y
  nlinarith

theorem mulLeMax (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.sizeIdentity x y).trans (hG.add_memInProof hx hy)

theorem derivIdealSheafIterate_pow_le (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.sizeBound_7 x n).trans (hG.mulLeMax hn hx)

theorem sizeLePow_10 {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem infinitePlaceLeLogHeight {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.sizeBound_5 hu).trans ?_
  refine le_trans ?_ (hG.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem logLeCard {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.sizeBound_9 hu).trans (hG.mulLeMax hs le_rfl)

theorem valuationBound_19 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.sizeLeCard hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.mulLeMax (hG.factorialLeExp hα) h1) (by omega)

theorem sizeLePow_16 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.valuationBound_19 hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem sizeLePow_24 [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (hvImpl : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.valuationBound_19 hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hvImpl p
  · exact hM p q

theorem sizeLePow_28 [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (hvImpl : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.infinitePlaceLeLogHeight hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.mulLeMax hG (hM k l) (hvImpl l)

end Level

end ProjectiveVarietiesCondition_2

end Arithmetic.CurveReduction
