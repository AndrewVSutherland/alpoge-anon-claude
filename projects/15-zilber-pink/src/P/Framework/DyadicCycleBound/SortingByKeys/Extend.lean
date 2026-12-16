module
public import P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι κ A G Q J J' submoduleSubmonoidEnd powLtPowIffRight Kv : Type} {T s : ℕ}

lemma prodIdentityEq {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : PrImpl y' = PrImpl y := by
  have := prodIdentity_6 (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def extendInProof_2 (e : J → J') (e' : submoduleSubmonoidEnd → powLtPowIffRight) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : submoduleSubmonoidEnd → powLtPowIffRight} {y y' : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F}
lemma extendIdentity_3 (he : e.Injective) (heImpl : e'.Injective) (j t) :
    extendInProof_2 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap heImpl).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma jIdentity_11 {j} (h : extendInProof_2 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [extendInProof_2, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma extendEqZero {j} {k : powLtPowIffRight} (hk : ¬ ∃ a, e' a = k) : extendInProof_2 e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma extendIffInl (he : e.Injective) (heImpl : e'.Injective) (i j) :
    (∀ k, extendInProof_2 e e' y (e i, .inl (.inr k)) = extendInProof_2 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extendIdentity_3 he heImpl i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (extendIdentity_3 he heImpl j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (extendIdentity_3 he heImpl i (.inl (.inr a))).trans ((h a).trans (extendIdentity_3 he heImpl j (.inl (.inr a))).symm)
  · rw [extendEqZero hk, extendEqZero hk]
private lemma extendIdentity_7 (he : e.Injective) (heImpl : e'.Injective) : PrImpl (extendInProof_2 e e' y) = PrImpl y :=
  prodIdentityEq he (fun _ h => jIdentity_11 h) (fun j b => extendIdentity_3 he heImpl j (.inl (.inl b)))
    (fun j k => extendIdentity_3 he heImpl j (.inr k)) (extendIffInl he heImpl)
end

lemma inrDetLog {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, CompCondition (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : SubmoduleCardCondition_4 1 0 1 f g := by
  have hl : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, adjoinEqTop (x c (.inr ()) = 0), r, by simp,
    StarCastGtCondition.detLog (submoduleGt_2 hl hl hl fun a _ _ => a = 0), fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _, hr, fun x => ?_⟩
  have e : ∀ u : zMod T → Unit → F, (∏ c, adjoinEqTop (u c () = 0) : submoduleInProof_3) = adjoinEqTop (u = 0) := fun u => by
    rw [prodIdentity]
    exact propextExactsEq ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, sumIdentity_4, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype submoduleSubmonoidEnd] [Fintype powLtPowIffRight]

lemma embeddingNonemptyOfCardLe_2 (hJImpl : card J ≤ card J') (hK : card submoduleSubmonoidEnd ≤ card powLtPowIffRight) :
    SubmoduleCardCondition_4 1 0 1 (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Q) (J := J') (submoduleSubmonoidEnd := powLtPowIffRight) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine inrDetLog (fun z (qp : Q × J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv)) => extendInProof_2 e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => extendGt _ _ _) fun x => ?_
  simp only [submoduleInProof_87, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (extendIdentity_7 e.injective e'.injective).symm

lemma embeddingNonemptyOfCardLe_4 (hJImpl : card J ≤ card J') :
    SubmoduleCardCondition_4 1 0 1 (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) (submoduleInProof_93 (J := J') (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  refine inrDetLog (fun z (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv)) => extendInProof_2 e id (fun p => z (.inl p)) p)
    (fun _ => extendGt _ _ _) fun x => ?_
  simp only [submoduleInProof_93, Sum.elim_inl]
  symm
  refine prodIdentityEq (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => extendIdentity_3 (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => extendIdentity_3 (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => extendIffInl (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := jIdentity_11 (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def submoduleInProof_2 (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma prodGt_20 [Fintype A] [Fintype G] {f : (ι → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3} {L : (ι ⊕ A → F) → submoduleInProof_3}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : submoduleInProof_14 s L) (sg : ∀ x, SignTypeExactsCondition (L x)) (hr : ∀ n k, CompCondition (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    SubmoduleCardCondition_4 (card Q * s) 0 (card Q * card A) (fun x : zMod T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : zMod T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (submoduleInProof_2 q (z c)), fun w idealSpan_3 => r (submoduleInProof_2 idealSpan_3.1.1 w) idealSpan_3.1.2 idealSpan_3.2,
    by simp, StarCastGtCondition.detLog (submoduleGtProd (Φ := fun q w => L (submoduleInProof_2 q w)) fun q => submoduleInProof_40 (submoduleGt_5 hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sumIdentity_8 (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sumIdentity_10 fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sumIdentity_8]
    refine sum_congr rfl fun u _ => ?_
    simp only [submoduleInProof_2, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
