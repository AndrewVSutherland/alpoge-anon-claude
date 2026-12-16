module
public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def finrankBound_3 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def MvPolynomialSubringCondition (a κ n : ℕ) : Prop := finrankBound_3 a κ ≤ n ∧ n < finrankBound_3 a (κ + 1)

variable {a j k n κ w : ℕ}

lemma MvPolynomialSubringCondition.le (h : MvPolynomialSubringCondition a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma existsFinrankBoundLtSuccOfLe (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), MvPolynomialSubringCondition a κ n := by
  have hex : ∃ κ, n < finrankBound_3 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show finrankBound_3 a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma finrankLeFactorial (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : finrankBound_3 a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [finrankBound_3]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sumIdentity_41 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma powLeMul_4 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (adjoinEqTop (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, pIff]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | MvPolynomialSubringCondition a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | MvPolynomialSubringCondition a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [finrankBound_3] at this; omega
      _ ≤ wt S := by
        rw [sumIdentity_41 S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma submoduleGtAct_6 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    submoduleInProof_14 (20 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (o x = adjoinEqTop (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), addBound_2 (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : addBound_2 (act x · = 1) t ≤ card J := by unfold addBound_2; exact Finset.card_le_univ _
    omega
  have hallImpl : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt hJImpl
  have h1 := submoduleGtAddBound (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := submoduleSubmoduleGt_5.submoduleGt_7 (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => valuationLeOne (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => valuationLeOne (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 h1 h2) (fun x p => valuationLeOne (w + 1) (addBound_2 (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have hValuationLeOne : ∀ t : ℕ, normedFieldEqNorm (valuationLeOne (w + 1) (addBound_2 (act x · = 1) t)) = addBound_2 (act x · = 1) t :=
      fun t => kIdentity (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => valuationLeOne (w + 1) (addBound_2 (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (aIdentity_2 (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [iffAIdentity, ho']
      simp [addBoundIdentity, kIdentity hn, wt]
      convert Iff.rfl using 2
      rw [kIdentity]
      · congr
      · exact (Finset.card_le_univ _).trans_lt hJImpl
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => hValuationLeOne t, ?_⟩
      rw [iffAIdentity] at hq
      rw [hq]; simp [addBoundIdentity, kIdentity hn, wt]
      convert Iff.rfl using 2
      rw [kIdentity]
      · congr
      · exact (Finset.card_le_univ _).trans_lt hJImpl
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma submoduleGtAct_3 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    submoduleInProof_14 (50 * (card J + 1) * (j + k + 2)) fun x => adjoinEqTop (o x = adjoinEqTop (MvPolynomialSubringCondition a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, CompCondition fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := submoduleGtAct_6 (o := fun y => y (.inr false)) (n := finrankBound_3 a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (finrankLeFactorial (by omega) hk)
  have h2 := submoduleGtAct_6 (o := fun y => y (.inr true)) (n := finrankBound_3 a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (finrankLeFactorial (by omega) hk)
  have h3 := submoduleGt_2 (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 h1 h2) h3)
    (fun x b => if b then adjoinEqTop (wt (act x) < finrankBound_3 a (κ + 1)) else adjoinEqTop (wt (act x) < finrankBound_3 a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [iffAIdentity, hc, hf, ht]
        simp only [ne_eq, pIff, MvPolynomialSubringCondition, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [iffAIdentity] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, pIff, MvPolynomialSubringCondition, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
