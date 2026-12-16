module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma submoduleGt_98 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    submoduleInProof_14 (5 * w + 1) fun x => adjoinEqTop (normedFieldEqNorm (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact submoduleInProof_40 (submoduleSubmoduleGt_5.submoduleGt_7 w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 1))
      fun x => by simp [kIdentity hc]
  · exact submoduleInProof_40 oneGt fun x => oneIdentity_2 (by have := powStrictBound (a x); omega)

lemma submoduleGt_86 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    submoduleInProof_14 (5 * w + 1) fun x => adjoinEqTop (c ≤ normedFieldEqNorm (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact submoduleInProof_40 (submoduleSubmoduleGt_5.submoduleGt_7 w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 0))
      fun x => by simp [kIdentity hc]
  · exact submoduleInProof_27 (submoduleInProof_40 (submoduleGt_2 (CompCondition.const 0) (CompCondition.const 0) (CompCondition.const 0) fun _ _ _ => False)
      fun x => propextExactsEq (iff_false_intro (by have := powStrictBound (a x); omega))) (by omega)

lemma submoduleGtOff [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (h off H : ℕ) :
    submoduleInProof_14 (10 * w + 2) fun x => adjoinEqTop (off < h + normedFieldEqNorm (a x) ∧ h + normedFieldEqNorm (a x) ≤ H + off) :=
  submoduleInProof_27 (submoduleInProof_40 (submoduleGt_3 (submoduleGt_86 ha (off + 1 - h)) (submoduleGt_98 ha (H + off + 1 - h)))
    fun x => propextExactsEq (by omega)) (by omega)

omit [Val] in
lemma submoduleIdentity_119 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → z k = 0) : submoduleInProof_3) =
    2 ^ min n m := by
  refine (sumIdentity_8 (X := fun _ => F)
    fun (k : Fin n) (y : F) => (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → y = 0) : submoduleInProof_3)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → y = 0) : submoduleInProof_3) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, adjoinEqTop, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma submoduleGtMin [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (n : ℕ) :
    submoduleInProof_14 (1003 * (n + w + 1)) fun x => 2 ^ min n (normedFieldEqNorm (a x)) := by
  have h1 : submoduleInProof_14 (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      adjoinEqTop (∀ j, y (.inr (.inl j)) = adjoinEqTop (j.1 < normedFieldEqNorm fun i => a (fun k => y (.inl k)) i)) :=
    submoduleGt_28 (fun i => (ha i).supportEqAlgebraMap Sum.inl) fun j => CompCondition.existsArithmeticAbelianHeights _
  have h2 : submoduleInProof_14 (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      adjoinEqTop (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    submoduleGt fun k => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.const 0) fun p q _ => p = 0 → q = 0
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleCard (submoduleGt_3 h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (adjoinEqTop (∀ j, o j = adjoinEqTop (j.1 < normedFieldEqNorm (a x))) : submoduleInProof_3) =
      adjoinEqTop (o = fun j => adjoinEqTop (j.1 < normedFieldEqNorm (a x))) := propextExactsEq funext_iff.symm
  rw [inlEqSum, ← submoduleIdentity_119 (normedFieldEqNorm (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mulIdentity_11, ← mul_sum]
  eta_reduce
  simp only [e, sumIdentity_4, prodIdentity]

omit [Val] in
lemma natAddEqPow (z : Fin (T + w) → F) : normedFieldEqNorm (fun k => z (Fin.natAdd T k)) = normedFieldEqNorm z / 2 ^ T := by
  have hl := powStrictBound fun i : Fin T => z (Fin.castAdd w i)
  rw [sumIdentity] at hl
  rw [sumIdentity z, Fin.sum_univ_add, sumIdentity]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma submoduleGtMul_4 {s s' : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (h' : submoduleInProof_14 s' Ψ) :
    submoduleInProof_14 (s + s') fun x => Φ x * Ψ x :=
  submoduleInProof_14.mono (submoduleInProof_14.prodMemCard (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma minIdentity_5 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → submoduleInProof_3, submoduleInProof_14 (1100 * (n + T + w + 1)) f ∧
      ∀ x, normedFieldEqNorm (a x) ≤ off → f x = 2 ^ min n ((off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let addLtR (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := submoduleGtAdd (T + w) (a := fun _ => valuationLeOne (T + w) off) (b := fun y => mvPolynomialIdentity_6 (T + w) (addLtR y))
    (c := c) (fun _ => CompCondition.const _) (constGt fun i => (hd i).supportEqAlgebraMap Sum.inl) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.const 0)
  have hB := submoduleGtAdd (T + w) (a := q) (b := fun y => mvPolynomialIdentity_6 (T + w) (a' y)) (c := c)
    (fun _ => CompCondition.existsArithmeticAbelianHeights _) (constGt fun i => (ha i).supportEqAlgebraMap Sum.inl) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.const 0)
  have hP := submoduleGtMin (a := fun y k => q y (Fin.natAdd T k)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) n
  refine ⟨_, submoduleInProof_27 (submoduleCard (submoduleGtMul_4 (submoduleGt_3 hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + normedFieldEqNorm (ad x) < 2 ^ (T + w) := by have := powStrictBound (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => valuationLeOne (T + w) (if p.1 then off + normedFieldEqNorm (ad x) - normedFieldEqNorm (a x) else off + normedFieldEqNorm (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (normedFieldEqNorm (fun i => b (false, i)) = off + normedFieldEqNorm (ad x) ∧
      normedFieldEqNorm (fun i => b (false, i)) = normedFieldEqNorm (fun i => b (true, i)) + normedFieldEqNorm (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (aIdentity_2 h1), congrFun (aIdentity_2 (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, kIdentity hX, kIdentity (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', addLtR, sumFinEqSumRangeSumSubsetEq (Nat.le_add_left _ _),
    sumFinEqSumRangeSumSubsetEq (Nat.le_add_right _ _), kIdentity ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sumIdentity_4, b₀, ↓reduceIte]
  rw [natAddEqPow, kIdentity (by omega)]
  congr 3
  omega

omit [Val] in
lemma rangeEqQ {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma minEqQ {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : zMod T, min n ((q + normedFieldEqNorm g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : zMod T) : min n ((q + normedFieldEqNorm g) / 2 ^ T) = (q + normedFieldEqNorm g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := powStrictBound g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← rangeEqQ h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma offIdentity [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, normedFieldEqNorm (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := minIdentity_5 ha hd n hoff
  refine ⟨_, submoduleArgProdGt.loc (T := T) hf, fun x S hx hS hSo hSqrtBoundIdentity => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [minEqQ (by omega)]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
