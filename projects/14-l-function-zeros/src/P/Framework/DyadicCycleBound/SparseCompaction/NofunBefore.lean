module

public import P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

namespace LengthOfFnLengthNilTheory
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def hitImpl (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def equivPerm_28 (a : J) : F := A a + adjoinEqTop (hitImpl E g A B a)
def equivPerm_33 (s : J) : F := B s + adjoinEqTop (hitImpl E g A B (g.symm s))
def equivPerm_21 : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: valuationLtIsAlgebraic, A, B, a =>
    if hitImpl E g A B a then some (g a) else equivPerm_21 valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a

variable {E g A B} {valuationLtIsAlgebraic : List (Equiv.Perm J)} {a a' s : J}

lemma equivPermIff : equivPerm_28 E g A B a = 1 ↔ A a = 1 ∧ ¬ hitImpl E g A B a := by
  by_cases h : hitImpl E g A B a <;> simp [equivPerm_28, h]
  all_goals simp [h.1]

lemma equivPermIff_2 : equivPerm_33 E g A B s = 1 ↔ B s = 1 ∧ ¬ hitImpl E g A B (g.symm s) := by
  by_cases h : hitImpl E g A B (g.symm s) <;> simp [equivPerm_33, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma equivPermIdentity_13 (h : hitImpl E g A B a) : equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a = some (g a) := by simp [equivPerm_21, h]
lemma equivPermIdentity_11 (h : ¬ hitImpl E g A B a) :
    equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a = equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a := by simp [equivPerm_21, h]

lemma nilAbsurdEq (h : equivPerm_21 E valuationLtIsAlgebraic A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => simp [equivPerm_21] at h
  | cons g valuationLtIsAlgebraic ih =>
    by_cases hh : hitImpl E g A B a
    · rw [equivPermIdentity_13 hh] at h; cases h; exact hh
    · rw [equivPermIdentity_11 hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(equivPermIff.1 h1).1, (equivPermIff_2.1 h2).1, h3⟩

lemma equivPermEqNone (h : hitImpl E g A B a) : equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a = none := by
  rcases e : equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a with _ | s
  · rfl
  · exact ((equivPermIff.1 (nilAbsurdEq e).1).2 h).elim

lemma aIdentity_71 (h : equivPerm_21 E valuationLtIsAlgebraic A B a = some s) (h' : equivPerm_21 E valuationLtIsAlgebraic A B a' = some s) : a = a' := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => simp [equivPerm_21] at h
  | cons g valuationLtIsAlgebraic ih =>
    by_cases ha : hitImpl E g A B a <;> by_cases ha' : hitImpl E g A B a'
    · rw [equivPermIdentity_13 ha] at h; rw [equivPermIdentity_13 ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [equivPermIdentity_13 ha] at h; cases h; rw [equivPermIdentity_11 ha'] at h'
      exact ((equivPermIff_2.1 (nilAbsurdEq h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [equivPermIdentity_13 ha'] at h'; cases h'; rw [equivPermIdentity_11 ha] at h
      exact ((equivPermIff_2.1 (nilAbsurdEq h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [equivPermIdentity_11 ha] at h; rw [equivPermIdentity_11 ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma sDistinct_5 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : equivPerm_21 E valuationLtIsAlgebraic A B a = none)
    (h' : ∀ a', equivPerm_21 E valuationLtIsAlgebraic A B a' ≠ some s) : ∀ g ∈ valuationLtIsAlgebraic, g a ≠ s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => simp
  | cons g valuationLtIsAlgebraic ih =>
    have hn : ¬ hitImpl E g A B a := fun hh => by rw [equivPermIdentity_13 hh] at h; cases h
    rw [equivPermIdentity_11 hn] at h
    have hs' : ¬ hitImpl E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [equivPermIdentity_13 hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold hitImpl; exact ⟨ha, hs, e⟩)
    · refine ih (A := equivPerm_28 E g A B) (B := equivPerm_33 E g A B) (equivPermIff.2 ⟨ha, hn⟩)
        (equivPermIff_2.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : hitImpl E g A B a'
      · rw [equivPermEqNone ha'] at q; cases q
      · exact h' a' (by rw [equivPermIdentity_11 ha']; exact q)

lemma equivPermIdentity_6 : (adjoinEqTop (equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a ≠ none) : F) =
    adjoinEqTop (hitImpl E g A B a) + adjoinEqTop (equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a ≠ none) := by
  by_cases hh : hitImpl E g A B a <;> simp [equivPermIdentity_13, equivPermIdentity_11, equivPermEqNone, hh]

lemma equivPermIdentity_8 [Fintype J] (u : J → F) : existsMatrixFull (fun _ => 1) (equivPerm_21 E (g :: valuationLtIsAlgebraic) A B) u (some s) =
    adjoinEqTop (hitImpl E g A B (g.symm s)) * u (g.symm s) +
      existsMatrixFull (fun _ => 1) (equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B)) u (some s) := by
  simp only [existsMatrixFull]
  rw [← sumIdentity_4 (g.symm s) fun j => (adjoinEqTop (hitImpl E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : hitImpl E g A B j <;> simp [equivPermIdentity_13, equivPermIdentity_11, equivPermEqNone, hh, Equiv.eq_symm_apply]
end

lemma submoduleGtElim_6 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → submoduleInProof_3}
    (h : ∀ k, submoduleInProof_14 s fun x : ι ⊕ κ → F => adjoinEqTop (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : submoduleInProof_14 s' Φ) : submoduleInProof_14 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact submoduleInProof_4.use (g := G) (submoduleInProof_40 (submoduleGt h) fun _ => propextExactsEq funext_iff) h'

lemma submoduleGt_83 {subalgebraInProof_15 : Type} (L : Finset subalgebraInProof_15) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → subalgebraInProof_15 → F}, CompCondition o → CompCondition a → CompCondition b → (∀ t, CompCondition (f · t)) → (∀ t, CompCondition (f' · t)) →
    submoduleInProof_14 (129 * #L + 1) fun x => adjoinEqTop (o x = adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (submoduleGt_2 ho ha hb fun o a b => o = adjoinEqTop (a = 1 ∧ b = 1)).mono (by simp)
      fun x => propextExactsEq (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (submoduleGtElim_6 (κ := Unit) (G := fun x _ => adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (CompCondition.existsArithmeticAbelianHeights _) (ha.supportEqAlgebraMap Sum.inl) (hb.supportEqAlgebraMap Sum.inl) (fun t => (hf t).supportEqAlgebraMap Sum.inl)
        fun t => (hf' t).supportEqAlgebraMap Sum.inl)
      (submoduleGt_10 (ho.supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (.inr ())) ((hf t).supportEqAlgebraMap Sum.inl) ((hf' t).supportEqAlgebraMap Sum.inl)
        fun o w c c' => o = w * adjoinEqTop (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, mulIdentity_11]
    congr 2
    exact propextExactsEq (by rw [forall_mem_insert]; tauto)

variable {J subalgebraInProof_15 Kv : Type} [Fintype J] [Fintype subalgebraInProof_15] [Fintype Kv]

lemma submoduleGtEquivPerm (valuationLtIsAlgebraic : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → subalgebraInProof_15 → F} {u o : (ι → F) → J → Kv → F}, (∀ a, CompCondition (A · a)) →
    (∀ s, CompCondition (B · s)) → (∀ a, CompCondition (m · a)) → (∀ a t, CompCondition (f · a t)) → (∀ s t, CompCondition (f' · s t)) →
    (∀ a v, CompCondition (u · a v)) → (∀ s v, CompCondition (o · s v)) →
    submoduleInProof_14 ((400 * valuationLtIsAlgebraic.length + 1) * (card J * (card subalgebraInProof_15 + card Kv + 1))) fun x =>
      adjoinEqTop ((∀ a, m x a = adjoinEqTop (equivPerm_21 (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          existsMatrixFull (fun _ => 1) (equivPerm_21 (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x)) (u x · v)
            (some s)) := by
  induction valuationLtIsAlgebraic with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (submoduleGt_3 (submoduleGt fun a => submoduleGt_2 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (submoduleGt fun s => submoduleGt fun v => submoduleGt_2 (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card subalgebraInProof_15)])
      fun x => by simp [equivPerm_21, existsMatrixFull]
  | cons g valuationLtIsAlgebraic ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (submoduleGtElim_6 (κ := J)
      (G := fun x a => adjoinEqTop (hitImpl (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => submoduleInProof_40 (submoduleGt_83 univ (CompCondition.existsArithmeticAbelianHeights (Sum.inr a))
        ((hA a).supportEqAlgebraMap Sum.inl) ((hB (g a)).supportEqAlgebraMap Sum.inl) (fun t => (hf a t).supportEqAlgebraMap Sum.inl)
        fun t => (hf' (g a) t).supportEqAlgebraMap Sum.inl) fun x => by simp [hitImpl])
      (submoduleGtElim_6 (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => CompCondition.existsArithmeticAbelianHeights (.inr (.inl (.inl a))))
          (fun s => CompCondition.existsArithmeticAbelianHeights (.inr (.inl (.inr s))))
          (fun a => CompCondition.existsArithmeticAbelianHeights (.inr (.inr (.inl a)))) (fun a t => ((hf a t).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl)
          (fun s t => ((hf' s t).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl)
          (fun a v => ((hu a v).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl)
          fun s v => CompCondition.existsArithmeticAbelianHeights (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact submoduleInProof_27 (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (((hA a).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights _)
          fun c a h => c = a + h) (by norm_num)
      · exact submoduleInProof_27 (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (((hB s).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights _)
          fun c b h => c = b + h) (by norm_num)
      · exact submoduleInProof_27 (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (((hm a).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights _)
          fun c a h => c = a + h) (by norm_num)
      · exact submoduleGt_10 (CompCondition.existsArithmeticAbelianHeights _) (((ho s v).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights _)
          (((hu (g.symm s) v).supportEqAlgebraMap Sum.inl).supportEqAlgebraMap Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card subalgebraInProof_15), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine propextExactsEq (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [equivPermIdentity_6]; exact key _ _ _
      · rw [equivPermIdentity_8]; exact key _ _ _

end LengthOfFnLengthNilTheory

open LengthOfFnLengthNilTheory in
theorem mulLeCard_7 : ∃ c, ∀ (J subalgebraInProof_15 Kv : Type) [Fintype J] [Fintype subalgebraInProof_15] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option subalgebraInProof_15 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : subalgebraInProof_15 → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      submoduleInProof_14 (c * q ^ 2 * card J * (card subalgebraInProof_15 + card Kv + 1))
        fun x : Bool × J × Option subalgebraInProof_15 ⊕ J ⊕ Bool × J × Kv → F =>
        adjoinEqTop ((∀ a, x (.inr (.inl a)) = adjoinEqTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = existsMatrixFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J subalgebraInProof_15 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := cardLtMul (J := J) q
  refine ⟨fun k => equivPerm_21 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => aIdentity_71 h h',
    fun k a s h => nilAbsurdEq h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact sDistinct_5 (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card subalgebraInProof_15 + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (submoduleGtEquivPerm (ι := Bool × J × Option subalgebraInProof_15 ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => CompCondition.existsArithmeticAbelianHeights (.inl (false, a, none))) (fun s => CompCondition.existsArithmeticAbelianHeights (.inl (true, s, none)))
      (fun a => CompCondition.existsArithmeticAbelianHeights (.inr (.inl a))) (fun a t => CompCondition.existsArithmeticAbelianHeights (.inl (false, a, some t)))
      (fun s t => CompCondition.existsArithmeticAbelianHeights (.inl (true, s, some t))) (fun a v => CompCondition.existsArithmeticAbelianHeights (.inr (.inr (false, a, v))))
      fun s v => CompCondition.existsArithmeticAbelianHeights (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound
