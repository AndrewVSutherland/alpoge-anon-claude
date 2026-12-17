module
public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SumProductDefinableOn (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → submoduleInProof_3, SubmoduleValCondition s Φ ∧ ∀ x, P x → Φ x = adjoinEqTop (q x)

lemma SumProductDefinableOn.subringLinearMap (h : SubmoduleValCondition s fun x => adjoinEqTop (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SumProductDefinableOn P s q := by
  exact ⟨_, h, fun x hx => propextExactsEq (e x hx)⟩

lemma SumProductDefinableOn.mono (h : SumProductDefinableOn P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SumProductDefinableOn P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, submoduleInProof_27 hΦ hs, fun x hx => (hq x (hP x hx)).trans (propextExactsEq (e x hx))⟩

lemma SumProductDefinableOn.depGt (h : SumProductDefinableOn P s p) (h' : SumProductDefinableOn (fun x => P x ∧ p x) s' q) : SumProductDefinableOn P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = adjoinEqTop (p x ∧ q x)
  rw [hp x hx, submoduleEqMul]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [adjoinEqTop, h]

lemma SumProductDefinableOn.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SumProductDefinableOn (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SumProductDefinableOn P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, submoduleCard hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact submoduleSubmoduleGt_5.sumEqCountP (f x) fun b => e x b hx

lemma addGt_107 (h : SubmoduleValCondition s fun x => adjoinEqTop (P x)) {o : (ι → F) → F} (ho : CompCondition o) :
    SubmoduleValCondition (10 * s + 2) fun x => adjoinEqTop (o x = adjoinEqTop (P x)) := by
  have hb : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have hAevalMembershipLeOne : CompCondition fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := submoduleCard (B := Unit) ((submoduleInProof_14.val hAevalMembershipLeOne hb hb fun a c _ =>
    if a = 1 then (adjoinEqTop (c = 1) : submoduleInProof_3) else if c = 1 then -1 else 1).mul
      (actOutMatrix _ _ _ _ hb (submoduleGt_5 h Sum.inl)))
  refine submoduleInProof_40 (submoduleInProof_27 H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have h01Impl : (0 : F) ≠ 1 := by decide
  rcases aIdentity_3 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, adjoinEqTop, h01Impl, h01Impl.symm]

lemma submoduleInProof_198 {g : (ι → F) → κ → F} (h : submoduleInProof_4 s g) (hs : s ≤ s') : submoduleInProof_4 s' g := by
  exact submoduleInProof_27 h hs

lemma SumProductDefinableOn.disjointUnionImpl [Fintype κ] {g : (ι → F) → κ → F} (hP : SubmoduleValCondition s fun x => adjoinEqTop (P x))
    (h : SumProductDefinableOn (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    submoduleInProof_4 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : CompCondition fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := addGt_107 (submoduleGt_5 hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : SubmoduleValCondition (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => adjoinEqTop ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    submoduleGt_8 (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := submoduleCard (B := Unit) (h1.mul (submoduleIdentity_8 hc (submoduleGt_5 hΨ Sum.inl) h0))
  unfold submoduleInProof_4
  refine submoduleInProof_40 (submoduleInProof_27 H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have h01Impl : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [adjoinEqTop]
  · simp [hp, adjoinEqTop, h01Impl]
    rfl

variable {X submoduleSubmonoidEnd Kv : Type}

def FlipCondition (T : X → submoduleSubmonoidEnd → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace FlipCondition
variable {T : X → submoduleSubmonoidEnd → F} {r : X → F} {φ : X → X} (h : FlipCondition T r φ)
include h
lemma xIdentity_14 (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma evalIffFilter (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma statement_eq_proof_type {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.xIdentity_14 x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end FlipCondition

lemma submoduleSystemIdentity_21 [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, CompCondition (T · z k)) (hr : ∀ z, CompCondition (r · z))
    (hvImpl : ∀ z k, CompCondition (v · z k)) (ho : ∀ z k, CompCondition (o · z k)) (φ : (ι → F) → X → X) :
    SumProductDefinableOn (fun x => FlipCondition (T x) (r x) (φ x)) (2000 * card X * (card submoduleSubmonoidEnd + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option submoduleSubmonoidEnd → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have hInrIff : ∀ j k, CompCondition (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have hvalImpl : ∀ j k, CompCondition (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact hvImpl z k
    · exact ho z k
  have H := consMvPolynomial ι (X × Bool) (Option submoduleSubmonoidEnd) Kv (w + 1) tag val hct hInrIff hvalImpl
  refine ⟨_, submoduleInProof_27 H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => propextExactsEq ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.statement_eq_proof_type e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.statement_eq_proof_type e1 (add_right_cancel e2)]

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
