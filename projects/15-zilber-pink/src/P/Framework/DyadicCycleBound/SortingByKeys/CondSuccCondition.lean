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

variable {I I' submoduleSubmonoidEnd Kv : Type} {n : ℕ}

def InrInlCondition (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def InrInlCondition_2 [LT I] (T : submoduleSubmonoidEnd → Prop) (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def algebraMapMemEval (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F)

lemma valueEqZero_549 : algebraMapMemEval X 0 = 0 := rfl
lemma succIdentity_12 (p : Fin n) :
    algebraMapMemEval X p.succ = if X p.succ (.inr none) = 1 then p.succ else algebraMapMemEval X p.castSucc := rfl

lemma inrEqOne_3 (q : Fin (n + 1)) :
    algebraMapMemEval X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ algebraMapMemEval X q ∧ X (algebraMapMemEval X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [valueEqZero_549, Fin.le_zero_iff]
  | succ q ih =>
    rw [succIdentity_12]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def CondSuccCondition : Prop := ∀ p : Fin n, InrInlCondition fun c : Bool => X (cond c p.succ (algebraMapMemEval X p.castSucc))

lemma genIff (c : InrInlCondition_2 (fun _ => True) X) : CondSuccCondition X ↔ InrInlCondition X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨hplImpl, hl⟩ := (inrEqOne_3 X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (inrEqOne_3 X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (algebraMapMemEval X q.castSucc) (.inl t) :=
      hplImpl.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p hplImpl hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma succEqCastSucc (U : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) :
    (∀ p, U p = X (algebraMapMemEval X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, succIdentity_12, valueEqZero_549], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [succIdentity_12]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma cardGt_10 {ι : Type} (u : Bool → submoduleSubmonoidEnd ⊕ Option Kv → ι) :
    SubmoduleValCondition (10 ^ 6 * (card submoduleSubmonoidEnd + card Kv + 2)) fun x => adjoinEqTop (InrInlCondition fun c i => x (u c i)) := by
  refine submoduleInProof_27 (submoduleInProof_40 (actOutMatrix _ _ _ _ (CompCondition.existsArithmeticAbelianHeights (u true (.inr none))) <|
    actOutMatrix _ _ _ _ (CompCondition.existsArithmeticAbelianHeights (u false (.inr none))) <|
    submoduleGt_5 (submoduleCard_8 (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [InrInlCondition, DeductionImpl]

lemma curryGt : SubmoduleValCondition (10 ^ 7 * ((n + 1) * (card submoduleSubmonoidEnd + card Kv + 1)))
    fun x : Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv) → F => adjoinEqTop (CondSuccCondition x.curry) := by
  refine submoduleInProof_27 (submoduleGt_6 (B := Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv))
    (submoduleGt_3 (submoduleGt_3 (submoduleGt_8 (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _) (submoduleGt fun p : Fin n => submoduleGt fun i =>
        submoduleGt_3 (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inl (p.succ, .inr none))) (CompCondition.existsArithmeticAbelianHeights (.inr (p.succ, i)))
          (CompCondition.existsArithmeticAbelianHeights (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inl (p.succ, .inr none))) (CompCondition.existsArithmeticAbelianHeights (.inr (p.succ, i)))
          (CompCondition.existsArithmeticAbelianHeights (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (submoduleGt fun p : Fin n => cardGt_10 fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (algebraMapMemEval x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := succEqCastSucc x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [InrInlCondition] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [InrInlCondition] using h p⟩
  · simp
    nlinarith

lemma curryIdentity [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (submoduleSubmonoidEnd ⊕ Option Kv) → F) → submoduleInProof_3,
    SubmoduleValCondition (10 ^ 7 * (card I * (card submoduleSubmonoidEnd + card Kv + 1))) Φ ∧ (∀ x, SignTypeExactsCondition (Φ x)) ∧
    ∀ x, InrInlCondition_2 (fun _ => True) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, submoduleGt_5 curryGt (Prod.map o id), fun _ => SignTypeExactsCondition.adjoinEqTop _,
    fun x hx => propextExactsEq ?_⟩
  exact (genIff (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
