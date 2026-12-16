module
public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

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

section rationalImage
variable {I G N A B T V : Type} {ac : I → Prop}

lemma iffExactsAbsurd (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {toPArithmeticAction : G → N → F} {tg : G → N → T}
    {polynomialMvPolynomial_3 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ toPArithmeticAction (p i) (k i) ≠ toPArithmeticAction (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, InlIdentityInlCondition (fa g) (toPArithmeticAction g) (tg g) (polynomialMvPolynomial_3 g)) ↔ ∀ i, ac i → polynomialMvPolynomial_3 (p i) (k i) = polynomialMvPolynomial_3 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, fn, matrixInProof_26, finrankIdentity_2, valuationLeOne, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 matrixInProof_26 with rfl | rfl
    · exact absurd rfl finrankIdentity_2
    · exact valuationLeOne
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, psImpl, submoduleInProof_2⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, psImpl, rfl⟩, (ht i (σ i) hi hs psImpl.symm).2 (Or.inr rfl), submoduleInProof_2, H i hi,
      ?_⟩
    intro m isHomogeneousIdentity e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 isHomogeneousIdentity
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma cardFactorialIdentity (p : I → G) (isNonarchimedeanFactorial : I → A) (cardFactorial : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ isNonarchimedeanFactorial i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ cardFactorial i = n)
    (ht : ∀ i, ac i → tb (p i) (cardFactorial i) = ta (p i) (isNonarchimedeanFactorial i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (isNonarchimedeanFactorial i) = ta (p j) (isNonarchimedeanFactorial j) → i = j) :
    (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (isNonarchimedeanFactorial i) = vb (p i) (cardFactorial i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (isNonarchimedeanFactorial i) = ta (p i) (isNonarchimedeanFactorial j) ↔ j = i) :=
    fun i j hi' hj hiInProof_5 => ⟨fun e => (hi i j hi' hj hiInProof_5 (by rw [← hiInProof_5]; exact e)).symm, by rintro rfl; rfl⟩
  have hCardFactorialIdentity_2 : ∀ i j, ac j → p i = p j → tb (p i) (cardFactorial j) = ta (p i) (isNonarchimedeanFactorial j) := fun i j hj hiInProof_5 => by
    rw [hiInProof_5]; exact ht j hj
  refine (iffExactsAbsurd (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map isNonarchimedeanFactorial cardFactorial)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (toPArithmeticAction := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (polynomialMvPolynomial_3 := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj hiInProof_5 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj hiInProof_5 ⊢
    · exact key i j hi' hj hiInProof_5
    · rw [hCardFactorialIdentity_2 i j hj hiInProof_5]; exact key i j hi' hj hiInProof_5
    · rw [hCardFactorialIdentity_2 i i hi' rfl]; exact key i j hi' hj hiInProof_5
    · rw [hCardFactorialIdentity_2 i i hi' rfl, hCardFactorialIdentity_2 i j hj hiInProof_5]; exact key i j hi' hj hiInProof_5
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end rationalImage

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def valuationStrictBound (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma diteEqLeftDiteEqRightEq (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : valuationStrictBound ac ν v (ν i) = v i := by
  unfold valuationStrictBound
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma valueEqZero_687 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : valuationStrictBound ac ν v s = 0 := by
  simp [valuationStrictBound, h]
lemma valueEqZero_74 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = valuationStrictBound ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => diteEqLeftDiteEqRightEq hν hi, fun s hs => valueEqZero_687 hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, diteEqLeftDiteEqRightEq hν hi]
    · rw [h2 s hs, valueEqZero_687 hs]
lemma iffUnfold {R : Type} {v : I → R → F} {r : R} (hvImpl : ∀ i, v i r = 1) (s : S) :
    valuationStrictBound ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold valuationStrictBound; split_ifs with hs <;> simp [hvImpl, hs]
end mv

section fderivIdentityInl
variable {J submoduleSubmonoidEnd Kv L : Type} {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {i j : J}

abbrev ClosedAppSubAppData (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : Prop := c i (.inl true) = 1
abbrev inlSubDep (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : F := c i (.inl false)
def subDep (c : J → Bool ⊕ submoduleSubmonoidEnd → F) : J → J := (fderivIdentity c).choose
def valuationLtOne_5 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : J := if inlSubDep c i = 0 then i else subDep c i
def lead [Zero L] (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (lab : J → L) (i : J) : L := if ClosedAppSubAppData c i then lab (valuationLtOne_5 c i) else 0

private lemma yEqZero {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma subDep_8 (h : rangeRenaming c) : IsAlgebraicInlIdentityCondition c (subDep c) := (fderivIdentity c).choose_spec h
lemma subDepEqI (h : rangeRenaming c) (i : J) : subDep c (subDep c i) = i := ((subDep_8 h) i).1
lemma subDepIff_3 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : InlInrCondition c i j ↔ j = i ∨ j = subDep c i := (((subDep_8 h) i).2.2 a).2 j
lemma subDep_6 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : InlInrCondition c i (subDep c i) := (subDepIff_3 h a).2 (Or.inr rfl)
lemma subDep_4 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : ClosedAppSubAppData c (subDep c i) := (subDep_6 h a).2.1
lemma subDepDistinct (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : inlSubDep c i ≠ inlSubDep c (subDep c i) := (((subDep_8 h) i).2.2 a).1
lemma subDepIdentity_3 (i : J) : valuationLtOne_5 c i = i ∨ valuationLtOne_5 c i = subDep c i := by
  unfold valuationLtOne_5; split_ifs <;> simp
lemma exactsSubDep (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : ClosedAppSubAppData c (valuationLtOne_5 c i) := by
  rcases subDepIdentity_3 (c := c) i with e | e <;> rw [e]; exacts [a, subDep_4 h a]
lemma valueEqZero_270 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : inlSubDep c (valuationLtOne_5 c i) = 0 := by
  unfold valuationLtOne_5; split_ifs with h0; exacts [h0, yEqZero h0 (subDepDistinct h a)]
lemma subDepIdentity_4 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : valuationLtOne_5 c (subDep c i) = valuationLtOne_5 c i := by
  have r := subDepDistinct h a
  unfold valuationLtOne_5
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact subDepEqI h i
  · exact absurd (yEqZero h2 r) h1
lemma logIdentity_16 (h : rangeRenaming c) (e : valuationLtOne_5 c i = valuationLtOne_5 c j) : j = i ∨ j = subDep c i := by
  rcases subDepIdentity_3 (c := c) i with condInr | condInr <;> rcases subDepIdentity_3 (c := c) j with argInProof | argInProof <;>
    rw [condInr, argInProof] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, subDepEqI h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← subDepEqI h i, e, subDepEqI h])

lemma subDepIdentity_5 {V : Type} (w : J → V) : InlIdentityInlCondition (ClosedAppSubAppData c) (inlSubDep c) (fun j k => c j (.inr k)) w ↔
    rangeRenaming c ∧ ∀ i, ClosedAppSubAppData c i → w i = w (subDep c i) := by
  by_cases h : rangeRenaming c
  · rw [iffInrExacts (toPArithmeticAction := inlSubDep c) (tg := fun j k => c j (.inr k)) (subDep c)
      fun i a => ⟨subDep_4 h a, subDepDistinct h a, fun k ackBound_6 => ?_⟩]
    · simp [h]
    · rw [← subDepIff_3 h a, InlInrCondition, funext_iff]
      exact ⟨fun e => ⟨a, ackBound_6, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, evalFderiv, tj, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, evalFderiv, congrFun tj⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma rangeRenamingIdentity_2 (x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : PrImpl x = adjoinEqTop (rangeRenaming (fun j k => x (j, .inl k)) ∧
    ∀ i, ClosedAppSubAppData (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (subDep (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [inlIdentity_3]
  exact propextExactsEq (subDepIdentity_5 (c := fun j k => x (j, .inl k)) _)

lemma subDepIdentity {G X matrixInProof_2 V : Type} [Zero L] (h : rangeRenaming c) (p : J → G) (k : J → matrixInProof_2) (lab : J → L) {fb : G → F × matrixInProof_2 → F}
    {ta : G → X → L} {tb : G → F × matrixInProof_2 → L} {va : G → X → V} {vb : G → F × matrixInProof_2 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ p i = g ∧ (inlSubDep c i, k i) = n)
    (hp : ∀ i, ClosedAppSubAppData c i → p (subDep c i) = p i) (ht : ∀ i, ClosedAppSubAppData c i → tb (p i) (inlSubDep c i, k i) = lead c lab i)
    (hi : ∀ i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → p i = p j → inlSubDep c i = inlSubDep c j → lab i = lab j → i = j) :
    (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, ClosedAppSubAppData c i → vb (p i) (inlSubDep c i, k i) = vb (p (subDep c i)) (inlSubDep c (subDep c i), k (subDep c i)) := by
  have hSwapInl : ∀ i, ClosedAppSubAppData c i → p (valuationLtOne_5 c i) = p i := fun i a => by
    rcases subDepIdentity_3 (c := c) i with e | e <;> rw [e]
    exact hp i a
  have hCardFactorialIdentity_2 : ∀ i j, ClosedAppSubAppData c j → p i = p j → tb (p i) (inlSubDep c j, k j) = lab (valuationLtOne_5 c j) := fun i j evalFderiv hiInProof_5 => by
    rw [hiInProof_5, ht j evalFderiv]
    simp [lead, evalFderiv]
  refine (iffExactsAbsurd (ac := ClosedAppSubAppData c) (subDep c) p (fun i => Sum.inr (inlSubDep c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (toPArithmeticAction := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (polynomialMvPolynomial_3 := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨subDep_4 h a, hp i a, by simpa using subDepDistinct h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a evalFderiv hiInProof_5
    simp only [Sum.elim_inr]
    rw [hCardFactorialIdentity_2 i i a rfl, hCardFactorialIdentity_2 i j evalFderiv hiInProof_5]
    constructor
    · intro e
      refine logIdentity_16 h (hi _ _ (exactsSubDep h a) (exactsSubDep h evalFderiv) ?_ ((valueEqZero_270 h a).trans (valueEqZero_270 h evalFderiv).symm) e)
      rw [hSwapInl i a, hSwapInl j evalFderiv, hiInProof_5]
    · rintro (rfl | rfl); exacts [rfl, congrArg lab (subDepIdentity_4 h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end fderivIdentityInl

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
