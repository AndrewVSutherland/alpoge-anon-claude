module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.LinearOrderKeyCondition
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory.submoduleInProof_134
open hPowIdentity_7
set_option linter.unusedSectionVars false

abbrev integralBoundZMod (u : ℕ) := List (zMod u × Fin u)
def integralBound {u} (b : ZMod 2) (p : zMod u) : zMod (u + 1) := Fin.cons b p
def lift {u} (L : integralBoundZMod u) : integralBoundZMod (u + 1) := L.map fun l => (integralBound 0 l.1, l.2.succ)
def toRingHomEqFinrank : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 0, 0) :: lift (toRingHomEqFinrank u)
def submoduleBound_20 : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => lift (submoduleBound_20 u) ++ (integralBound 1 1, 0) :: lift (toRingHomEqFinrank u)
def integralBoundLift : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 1, 0) :: lift (integralBoundLift u)
def val : ∀ {u}, zMod u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma bIdentity_48 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma integralBoundIdentity_4 (a b) (p q : zMod u) : integralBound a p + integralBound b q = integralBound (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [integralBound]
lemma zModConsSelfTail {P : zMod (u + 1) → Prop} (h0 : ∀ p, P (integralBound 0 p)) (h1 : ∀ p, P (integralBound 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases bIdentity_48 (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma fMemTop_2 (p : zMod u) : val (integralBound 0 p) = val p := by
  simp [val, integralBound]
lemma maximalIdealEqOne (p : zMod u) : val (integralBound 1 p) = 2 ^ u + val p := by
  simp [val, integralBound, show (1 : ZMod 2).val = 1 from rfl]
lemma zModEqZero_17 : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma valuationEqOne (p : zMod u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : zMod (u + 1)) = integralBound 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using zModConsSelfTail with
    | h0 p => rw [integralBoundIdentity_4, zero_add, fMemTop_2, maximalIdealEqOne, pow_succ]; have := ih p; omega
    | h1 p => rw [integralBoundIdentity_4, zModEqZero_17, fMemTop_2, maximalIdealEqOne, pow_succ]; have := ih p; omega
lemma valueEqZero_2 : val (0 : zMod u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : zMod (u + 1)) = integralBound 0 0 from (Fin.cons_self_tail 0).symm, fMemTop_2, ih]

noncomputable def pairIdentity_3 : integralBoundZMod u → (zMod u → α) → zMod u → α
  | [], it => it
  | l :: L, it => pairIdentity_3 L (minMax_3 l it)
lemma pairIdentityIdentity_9 (L L' : integralBoundZMod u) (it : zMod u → α) : pairIdentity_3 (L ++ L') it = pairIdentity_3 L' (pairIdentity_3 L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma keyPairIdentity (L L' : integralBoundZMod u) (it : zMod u → α) (h : ValuationSubringEquivPermToLexData key (L ++ L') it) :
    ValuationSubringEquivPermToLexData key L' (pairIdentity_3 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma minMaxIdentity (l : zMod u × Fin u) (it : zMod (u + 1) → α) (b) :
    (fun p => minMax_3 (integralBound 0 l.1, l.2.succ) it (integralBound b p)) = minMax_3 l fun p => it (integralBound b p) := by
  funext p
  simp only [minMax_3, integralBoundIdentity_4, add_zero, show integralBound b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma pairIdentityIdentity_8 (L : integralBoundZMod u) (it : zMod (u + 1) → α) (b p) :
    pairIdentity_3 (lift L) it (integralBound b p) = pairIdentity_3 L (fun p => it (integralBound b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, pairIdentity_3] at ih ⊢
    rw [ih, minMaxIdentity]
lemma keyGtIntegralBound (L : integralBoundZMod u) (it : zMod (u + 1) → α) (b) (h : ValuationSubringEquivPermToLexData key (lift L) it) :
    ValuationSubringEquivPermToLexData key L fun p => it (integralBound b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← minMaxIdentity]; exact ih _ h.2)
    have := h.1 (integralBound b p); simp only [integralBoundIdentity_4, add_zero] at this; exact this hp
lemma integralBoundEqMin (x p : zMod u) (it : zMod (u + 1) → α) :
    minMax_3 (integralBound 1 x, 0) it (integralBound 0 p) = min (it (integralBound 0 p)) (it (integralBound 1 (p + x))) := by
  have h0 : integralBound 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [minMax_3]; rw [h0, if_pos rfl, integralBoundIdentity_4, zero_add]
lemma step1Impl (x p : zMod u) (it : zMod (u + 1) → α) :
    minMax_3 (integralBound 1 x, 0) it (integralBound 1 p) = max (it (integralBound 1 p)) (it (integralBound 0 (p + x))) := by
  have h0 : integralBound 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [minMax_3]; rw [h0, if_neg (by decide), integralBoundIdentity_4, zModEqZero_17]

lemma maxNonneg_2 (l) (it : zMod u → α) (p) : ∃ q, minMax_3 l it p = it q := by
  unfold minMax_3
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma pairIdentityIdentity_6 (L : integralBoundZMod u) (it : zMod u → α) (p) : ∃ q, pairIdentity_3 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (minMax_3 l it)
    obtain ⟨r, hr⟩ := maxNonneg_2 l it q
    exact ⟨r, hq.trans hr⟩
lemma pairIdentityIdentity_7 (L : integralBoundZMod u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : zMod u → α) (p) :
    ∃ q, it p = pairIdentity_3 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, minMax_3 l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases bIdentity_48 (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [minMax_3, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (minMax_3 l it) r
    exact ⟨q, hr.symm.trans hq⟩

def MatrixZModCondition_6 (it : zMod u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def matrixInProof_28 (it : zMod u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma algebraicIndependentAlgebraic {L : integralBoundZMod u} (ih : ∀ it : zMod u → α, matrixInProof_28 it → MatrixZModCondition_6 (pairIdentity_3 L it)) (it : zMod (u + 1) → α)
    (h0 : matrixInProof_28 fun p => it (integralBound 0 p)) (h1 : matrixInProof_28 fun p => it (integralBound 1 p))
    (h : ∀ t p q, t ≤ it (integralBound 0 p) → t ≤ it (integralBound 1 q)) : MatrixZModCondition_6 (pairIdentity_3 (lift L) it) := by
  intro P Q hPQ
  induction P using zModConsSelfTail <;> induction Q using zModConsSelfTail <;>
    simp only [pairIdentityIdentity_8, fMemTop_2, maximalIdealEqOne] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := pairIdentityIdentity_6 L (fun p => it (integralBound 0 p)) p
    obtain ⟨q', hq⟩ := pairIdentityIdentity_6 L (fun p => it (integralBound 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := valuationEqOne q; omega
  · exact ih _ h1 p q (by omega)

lemma zModMatrix_8 (u) : ∀ it : zMod u → α, matrixInProof_28 it → MatrixZModCondition_6 (pairIdentity_3 (toRingHomEqFinrank u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [toRingHomEqFinrank, pairIdentity_3]
    refine algebraicIndependentAlgebraic ih _ ?_ ?_ ?_ <;> simp only [integralBoundEqMin, step1Impl, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, fMemTop_2, maximalIdealEqOne] at hpq ⊢ <;>
        have := valuationEqOne p <;> have := valuationEqOne q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, fMemTop_2, maximalIdealEqOne] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := valuationEqOne p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := valuationEqOne p; omega⟩

lemma MatrixZModCondition_6.finrankBound_3 {it : zMod u → α} (h : MatrixZModCondition_6 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := valuationEqOne p; omega

lemma zModPairIdentity (u) : ∀ it : zMod u → α, MatrixZModCondition_6 (pairIdentity_3 (submoduleBound_20 u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [submoduleBound_20, pairIdentityIdentity_9, pairIdentity_3]
    refine algebraicIndependentAlgebraic (zModMatrix_8 u) _ ?_ ?_ ?_ <;> simp only [integralBoundEqMin, step1Impl, pairIdentityIdentity_8] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (integralBound 0 p)).finrankBound_3 t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (integralBound 1 p)).finrankBound_3 t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := valuationEqOne p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := valuationEqOne p; omega⟩
    · intro p q hpq
      have := valuationEqOne p; have := valuationEqOne q; omega

lemma zModKey (hk : Monotone key) (u) : ∀ it : zMod u → α, MatrixZModCondition_6 it → ValuationSubringEquivPermToLexData key (integralBoundLift u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [integralBoundLift, ValuationSubringEquivPermToLexData] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : minMax_3 (integralBound 1 1, 0) it = it := by
      funext P
      induction P using zModConsSelfTail with
      | h0 p =>
        rw [integralBoundEqMin, min_eq_left (hs _ _ ?_)]; rw [fMemTop_2, maximalIdealEqOne]; have := valuationEqOne p; omega
      | h1 p =>
        rw [step1Impl, max_eq_left (hs _ _ ?_)]; rw [fMemTop_2, maximalIdealEqOne]; have := valuationEqOne (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (integralBound b p))
      (fun p q h => hs _ _ (by simpa [val, integralBound] using h)) (keyGtIntegralBound _ _ b hp)
    have cross p q (hk' : key (it (integralBound 0 p)) = key (it (integralBound 1 q))) : it (integralBound 0 p) = it (integralBound 1 q) := by
      have h0 := valuationEqOne (0 : zMod u); have := valuationEqOne p
      rw [zero_add, valueEqZero_2] at h0
      have k1Impl := hk (hs (integralBound 0 p) (integralBound 0 1) (by rw [fMemTop_2, fMemTop_2]; omega))
      have k2Impl := hk (hs (integralBound 0 1) (integralBound 1 0) (by rw [fMemTop_2, maximalIdealEqOne]; omega))
      have k3 := hk (hs (integralBound 1 0) (integralBound 1 q) (by rw [maximalIdealEqOne, maximalIdealEqOne, valueEqZero_2]; omega))
      have powEqMul_2 := h1 (integralBound 0 1)
      rw [integralBoundIdentity_4, zero_add, show (1 + 1 : zMod u) = 0 from funext fun _ => zModEqZero_17] at powEqMul_2
      rw [hh 0 p 1 (by order), powEqMul_2 (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using zModConsSelfTail <;> induction Q using zModConsSelfTail
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma submoduleBoundEqOne (u) : (∀ l ∈ toRingHomEqFinrank u, l.1 l.2 = 1) ∧ ∀ l ∈ submoduleBound_20 u, l.1 l.2 = 1 := by
  induction u <;> simp only [toRingHomEqFinrank, submoduleBound_20, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, integralBound, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem existsSConditionSubmodule : hPowIdentity_7.LinearOrderKeyCondition := by
  have hm : ∀ u, (toRingHomEqFinrank u).length = u ∧ (integralBoundLift u).length = u := fun u => by
    induction u <;> simp_all [toRingHomEqFinrank, integralBoundLift, lift]
  have hs : ∀ u, (submoduleBound_20 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [submoduleBound_20, lift]; nlinarith
  intro u
  refine ⟨submoduleBound_20 u ++ integralBoundLift u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := zModKey hk u _ (zModPairIdentity u it) (keyPairIdentity _ _ _ hp)
    obtain ⟨p', hp'⟩ := pairIdentityIdentity_7 _ (submoduleBoundEqOne u).2 it p
    obtain ⟨q', hq'⟩ := pairIdentityIdentity_7 _ (submoduleBoundEqOne u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : integralBoundZMod u) (it : zMod u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        ValuationSubringEquivPermToLexData key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := maxNonneg_2 l it p
      obtain ⟨q', hq⟩ := maxNonneg_2 l it q
      rw [hp, hq]; exact h _ _

end MulUnusedSectionVarsTheory.submoduleInProof_134
