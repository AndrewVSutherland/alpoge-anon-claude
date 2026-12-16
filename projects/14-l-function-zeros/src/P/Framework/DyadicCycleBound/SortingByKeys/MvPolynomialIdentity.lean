module

public import P.Framework.DyadicCycleBound.SortingByKeys.SumAssocG
public import P.Framework.DyadicCycleBound.SortingByKeys.Submodule
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {I J J' submoduleSubmonoidEnd Kv tupleInProof_2 : Type}

def mvPolynomialInProof_2 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def cardLeFactorial (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def mvPolynomialIdentity_6 (e : J → J') (f : tupleInProof_2 → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma diteEqLeftEq_4 {e : J → J'} (he : e.Injective) (f : tupleInProof_2 → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F)
    (j k) :
    mvPolynomialIdentity_6 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [mvPolynomialIdentity_6, o, dite_true, he o.choose_spec]

lemma mapInlMapInrEq {e : J → J'} (he : e.Injective) {f : tupleInProof_2 → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) :
    PrImpl y = PrImpl (mvPolynomialIdentity_6 e f y) := by
  rw [prodIdentity_6 (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (mvPolynomialIdentity_6 e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [PrImpl, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [diteEqLeftEq_4 he] using h, rfl⟩
    · simp [mvPolynomialIdentity_6, o] at h
  · intro _ i _
    refine ⟨fun b => diteEqLeftEq_4 he f y i _, fun k => diteEqLeftEq_4 he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [diteEqLeftEq_4 he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma embeddingNonemptyOfCardLe_6 [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (hvImpl : card Kv ≤ v) :
    SubmoduleCardCondition_10 (N * (5 * (h + τ) + 3)) (N * τ) (submoduleInProof_134 (n := n + 1) grpOverEqSpan)
      (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := existsSubmodule_5 (τ := τ) grpOverEqSpan (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hvImpl)
  refine SubmoduleCardCondition_10.target (SubmoduleCardCondition_10.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (mvPolynomialIdentity_6 e1 (Function.invFun e2))
    (fun _ => CompCondition.diteTrueDiteFalseGt (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const 0)
    (mapInlMapInrEq e1.injective (Function.invFun_surjective e2.injective))

lemma equivGtAdd [Nonempty I] [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (hvImpl : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, mvPolynomialInProof_2 (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧
      InrInlCondition_7 (N * (5 * (h + τ) + 3)) (N * τ) (cardLeFactorial σ)
        (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold InrInlCondition_7
    refine ((embeddingNonemptyOfCardLe_6 (n := n) grpOverEqSpan (by omega) hN hvImpl).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .existsArithmeticAbelianHeights _).congr fun x => propextExactsEq ?_
    simp [funext_iff, cardLeFactorial, o.surjective.forall]

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
