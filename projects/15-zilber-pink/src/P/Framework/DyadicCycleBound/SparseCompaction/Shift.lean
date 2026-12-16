module
public import P.Framework.DyadicCycleBound.SparseCompaction.Deduction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def existsMatrixFull {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, adjoinEqTop (S j = 1 ∧ ν j = p) * v j

namespace CompColTheory
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma valueEqZero_236 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : existsMatrixFull S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [valueEqZero_9 fun h' => h j h'.1 h'.2, zero_mul]

lemma trueAndEqIffGt (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : existsMatrixFull S ν v (ν j) = v j := by
  unfold existsMatrixFull
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [valueEqZero_9 fun h' => hi (h h'.1 hj h'.2), zero_mul], oneIdentity_2 ⟨hj, rfl⟩, one_mul]

lemma iffZeroNeOne (h : Set.InjOn ν {j | S j = 1}) {p : P} : existsMatrixFull S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [valueEqZero_236 hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (trueAndEqIffGt h hj).trans hj

lemma keySumEqSingleGt (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    existsMatrixFull (existsMatrixFull S ν S) ν' (existsMatrixFull S ν v) p = existsMatrixFull S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, adjoinEqTop (existsMatrixFull S ν S q = 1 ∧ ν' q = p) * (adjoinEqTop (S j = 1 ∧ ν j = q) * v j) =
      adjoinEqTop (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [valueEqZero_9 (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [trueAndEqIffGt h hj]; simp [hj]
    · simp [hj]
  calc existsMatrixFull (existsMatrixFull S ν S) ν' (existsMatrixFull S ν v) p
      = ∑ q, adjoinEqTop (existsMatrixFull S ν S q = 1 ∧ ν' q = p) * ∑ j, adjoinEqTop (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, adjoinEqTop (existsMatrixFull S ν S q = 1 ∧ ν' q = p) * (adjoinEqTop (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def ValuationConditionInjOnCondition (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (ValuationCondition : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, ValuationCondition S → Set.InjOn (ν S) {j | S j = 1}) ∧
  submoduleInProof_14 s fun x : J ⊕ (J ⊕ P) × Kv → F => adjoinEqTop (ValuationCondition (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    existsMatrixFull (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def ValuationConditionInjOnCondition_2 {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (ValuationCondition : (zMod T × Q → F) → Prop)
    (ν : (zMod T × Q → F) → zMod T × Q → zMod T × Q') : Prop :=
  (∀ S, ValuationCondition S → Set.InjOn (ν S) {p | S p = 1}) ∧
  subalgebraInProof_7 s fun x : zMod T → Q ⊕ (Q ⊕ Q') × Kv → F => adjoinEqTop (ValuationCondition (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = existsMatrixFull (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → zMod T) (S : zMod T × Q → F) (p : zMod T × Q) : zMod T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma shiftIdentity_19 (ν : (Q → F) → Q → Q₁) (sh : Q₁ → zMod T) (S v : zMod T × Q → F) (g : zMod T) (p : Q₁) :
    existsMatrixFull S (shift ν sh S) v (g + sh p, p) =
      existsMatrixFull (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [existsMatrixFull]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [valueEqZero_9, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (propextExactsEq ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma ValuationConditionInjOnCondition.shift {ValuationCondition : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : ValuationConditionInjOnCondition s Kv ValuationCondition ν) (sh : Q₁ → zMod T) :
    ValuationConditionInjOnCondition_2 s Kv (fun S => ∀ g, ValuationCondition fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [CompColTheory.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := prodGt_3 (T := T) (submoduleGt_5 h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : zMod T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : zMod T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine submoduleArg H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prodIdentity]
    refine propextExactsEq ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, shiftIdentity_19]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (shiftIdentity_19 ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma ValuationConditionInjOnCondition_2.comp {G : (zMod T × Q → F) → Prop} {ν : (zMod T × Q → F) → zMod T × Q → zMod T × Q₁}
    {G' : (zMod T × Q₁ → F) → Prop} {ν' : (zMod T × Q₁ → F) → zMod T × Q₁ → zMod T × Q₂}
    (h : ValuationConditionInjOnCondition_2 s (Option Kv) G ν) (h' : ValuationConditionInjOnCondition_2 s' Kv G' ν') :
    ValuationConditionInjOnCondition_2 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (existsMatrixFull S (ν S) S))
      fun S p => ν' (existsMatrixFull S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : existsMatrixFull S (ν S) S (ν S p₁) = 1 := (trueAndEqIffGt (h.1 S hG) h₁).trans h₁
    have a₂ : existsMatrixFull S (ν S) S (ν S p₂) = 1 := (trueAndEqIffGt (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := elimGt_2 (B := Q₁ × Option Kv)
      (matrixIdentity_25 (argRelGt h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (argRelGt h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine submoduleArg H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← submoduleEqMul]
    refine (submoduleSubmoduleGt_5.sumEqCountP (fun g (c : Q₁ × Option Kv) => existsMatrixFull (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => existsMatrixFull (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, keySumEqSingleGt (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, keySumEqSingleGt (h.1 _ hG)]

lemma ValuationConditionInjOnCondition_2.mono {G : (zMod T × Q → F) → Prop} {ν : (zMod T × Q → F) → zMod T × Q → zMod T × Q₂}
    (h : ValuationConditionInjOnCondition_2 s Kv G ν) (hs : s ≤ s') : ValuationConditionInjOnCondition_2 s' Kv G ν := by
  exact ⟨h.1, submoduleArg h.2 hs fun _ => rfl⟩

omit [Val] in
lemma shiftLeCol {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → zMod T) {S : zMod T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : zMod T) :
    wt (fun p => existsMatrixFull S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | existsMatrixFull S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iffZeroNeOne h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end CompColTheory
end
end ArithmeticProofFramework.DyadicCycleBound
