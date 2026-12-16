module
public import P.Framework.DyadicCycleBound.SparseCompaction.AddGtCard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma cardGt_7 {B : Type} [Fintype B] {p : (zMod T → ι ⊕ B → F) → Prop} {q : (zMod T → ι → F) → Prop}
    (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (f : (zMod T → ι → F) → zMod T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : subalgebraInProof_7 (card B + s) fun x => adjoinEqTop (q x) :=
  submoduleArg (elimGt_2 h) le_rfl fun x => (submoduleSubmoduleGt_5.sumEqCountP (f x) fun b => e x b).symm

lemma addGt_40 {p q : (zMod T → ι → F) → Prop} (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (h' : subalgebraInProof_7 s' fun x => adjoinEqTop (q x)) :
    subalgebraInProof_7 (s + s') fun x => adjoinEqTop (p x ∧ q x) :=
  submoduleArg (matrixIdentity_25 h h') le_rfl fun x => submoduleEqMul _ _

lemma cardGt_8 {I : Type} [Fintype I] {p : I → (zMod T → ι → F) → Prop} (h : ∀ i, subalgebraInProof_7 s fun x => adjoinEqTop (p i x)) :
    subalgebraInProof_7 (card I * s) fun x => adjoinEqTop (∀ i, p i x) := by
  have key (S : Finset I) : subalgebraInProof_7 (S.card * s) fun x => adjoinEqTop (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (submoduleArgProdGt.loc (T := T) (oneGt (s := 0) (ι := ι))) (by simp) fun x => by simp [adjoinEqTop]
    | insert a S ha ih =>
      exact submoduleArg (addGt_40 (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact submoduleArg (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def SubmoduleValuationConditionCondition (Kv : Type) (s : ℕ) (ValuationCondition : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  submoduleInProof_14 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = valuationStrictBound (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def ValuationConditionInlCondition (Kv : Type) (s : ℕ) (ValuationCondition : (zMod T × J → C → F) → Prop)
    (Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × P)) : Prop :=
  subalgebraInProof_7 s fun x : zMod T → (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = valuationStrictBound (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma ValuationConditionInlCondition.mono {ValuationCondition : (zMod T × J → C → F) → Prop} {Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × P)}
    (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (hs : s ≤ s') : ValuationConditionInlCondition Kv s' ValuationCondition Ψ :=
  submoduleArg h hs fun _ => rfl

lemma SubmoduleValuationConditionCondition.addGtCard {ValuationCondition : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : SubmoduleValuationConditionCondition Kv s ValuationCondition φ) (d : P → zMod T) :
    ValuationConditionInlCondition Kv s (fun c => ∀ g, ValuationCondition fun a => c (g, a)) fun c => addGtCard d fun g => φ fun a => c (g, a) := by
  refine submoduleArg (prodGt_3 (T := T) (submoduleGt_5 h fun y => ((Sum.elim 0 d y.1 : zMod T), y))) le_rfl fun x => ?_
  rw [← submoduleEqProd]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, addIdentity_222]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := addIdentity_222 (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def rangeEqD {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  valuationStrictBound (mvPolynomialEqT Ψ) (c · t) o

lemma ValuationConditionInlCondition.aevalIdentity_5 [Fintype C] [Fintype Kv] {ValuationCondition : (zMod T × J → C → F) → Prop} {zMod_275 : (zMod T × J' → C → F) → Prop}
    {Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × (J' ⊕ P))}
    {toAffinePoint_50 : (zMod T × J' → C → F) → zMod T × J' → Option (zMod T × Q)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (h' : ValuationConditionInlCondition Kv s' zMod_275 toAffinePoint_50) :
    ValuationConditionInlCondition Kv (card J' * (card C + card Kv) + (s + s')) (fun c => ValuationCondition c ∧ zMod_275 (rangeEqD (Ψ c) c))
      fun c => aevalIdentity_5 (Ψ c) (toAffinePoint_50 (rangeEqD (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := addGt_40 (argRelGt (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (argRelGt (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (zMod T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → zMod T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := cardGt_7 (q := fun x => (ValuationCondition (c x) ∧ zMod_275 (rangeEqD (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = valuationStrictBound (PlaceImpl.aevalIdentity_5 (Ψ (c x)) (toAffinePoint_50 (rangeEqD (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g mvPolynomialInProof_22 => valuationStrictBound (mvPolynomialEqT (Ψ (c x))) (fun o => x o.1 (.inl o.2, mvPolynomialInProof_22.2)) (g, mvPolynomialInProof_22.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g mvPolynomialInProof_22 => valuationStrictBound (mvPolynomialEqT (Ψ (c x))) (fun o => x o.1 (.inl o.2, mvPolynomialInProof_22.2)) (g, mvPolynomialInProof_22.1) := by
      funext g mvPolynomialInProof_22
      rw [inlIdentity_35]; exact h1 g (.inl mvPolynomialInProof_22.1) mvPolynomialInProof_22.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [aevalIdentityIdentity_41]; exact h2 g q r
    | inr p => rw [aevalIdentityEqInr]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact inlIdentity_35 (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [aevalIdentityEqInr] at e; exact e
    · have e := hq g (.inl q) r; rw [aevalIdentityIdentity_41] at e; exact e

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
