module
public import P.Framework.DyadicCycleBound.SortingByKeys.TagZero
public import P.Framework.DyadicCycleBound.SortingByKeys.Submodule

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

variable {ι I J S N T V R subalgebraInProof_15 submoduleSubmonoidEnd subgroupElim : Type}

def elimCond (fa toPArithmeticAction : N → F) (tg : N → T → F) (polynomialMvPolynomial_3 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (toPArithmeticAction p.1)) (tg p.1)) (polynomialMvPolynomial_3 p.1)
lemma elimCondIdentity (fa toPArithmeticAction : N → F) (tg : N → T → F) (polynomialMvPolynomial_3 : N → V → F) :
    PrImpl (elimCond fa toPArithmeticAction tg polynomialMvPolynomial_3) = adjoinEqTop (InlIdentityInlCondition (fun n => fa n = 1) toPArithmeticAction tg polynomialMvPolynomial_3) := by
  exact inlIdentity_3 _
lemma elimCondGt {fa toPArithmeticAction : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomialMvPolynomial_3 : (ι → F) → N → V → F}
    (h1 : ∀ n, CompCondition (fa · n)) (h2 : ∀ n, CompCondition (toPArithmeticAction · n)) (h3 : ∀ n k, CompCondition (tg · n k)) (h4 : ∀ n k, CompCondition (polynomialMvPolynomial_3 · n k)) (p) :
    CompCondition fun x => elimCond (fa x) (toPArithmeticAction x) (tg x) (polynomialMvPolynomial_3 x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype subalgebraInProof_15] [Fintype submoduleSubmonoidEnd]
  [Fintype subgroupElim] {M k b : ℕ}

lemma submoduleGt_72 {fa toPArithmeticAction : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomialMvPolynomial_3 : (ι → F) → N → V → F}
    (h1 : ∀ n, CompCondition (fa · n)) (h2 : ∀ n, CompCondition (toPArithmeticAction · n)) (h3 : ∀ n k, CompCondition (tg · n k)) (h4 : ∀ n k, CompCondition (polynomialMvPolynomial_3 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1002 * (M * b ^ 3)) fun x => adjoinEqTop (InlIdentityInlCondition (fun n => fa x n = 1) (toPArithmeticAction x) (tg x) (polynomialMvPolynomial_3 x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((submoduleInProof_126 (J := N) (submoduleSubmonoidEnd := T) (Kv := V) hN hM hb).comp (g := fun x => elimCond (fa x) (toPArithmeticAction x) (tg x) (polynomialMvPolynomial_3 x))
    (elimCondGt h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => elimCondIdentity _ _ _ _

lemma cardLePow_6 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma cGt_5 [Nonempty ι] (a : F) : CompCondition fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def elimInProof_40 (v : R → F) (o : Option R) : F := o.elim 1 v

def ElimActCondition_2 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → subalgebraInProof_15 → F) (out : S → Option R → F) : Prop :=
  InlIdentityInlCondition (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma actIffOut {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → subalgebraInProof_15 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    ElimActCondition_2 act ν val nm out ↔ out = valuationStrictBound (act · = 1) ν fun i => elimInProof_40 (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (ElimActCondition_2 act ν val nm out ↔ out = valuationStrictBound (act · = 1) ν fun i => elimInProof_40 (val i)) := by
    intro hb
    have hp := cardFactorialIdentity (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [valueEqZero_74 hν]
    constructor
    · rintro ⟨hP, hZImpl⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (aIdentity_3 _).resolve_right h1
        | some r => exact hZImpl s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact iffUnfold (ac := fun i => act i = 1) (v := fun i => elimInProof_40 (val i)) (fun _ => rfl) s

lemma submoduleGtAct_2 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → subalgebraInProof_15 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, CompCondition (act · i))
    (h2 : ∀ i t, CompCondition fun x => nm (ν x i) t) (h3 : ∀ i r, CompCondition (val · i r)) (h4 : ∀ s o, CompCondition (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card subalgebraInProof_15 + card R + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1003 * (M * b ^ 3)) fun x => adjoinEqTop (ElimActCondition_2 (act x) (ν x) (val x) nm (out x)) := by
  have hP := submoduleGt_72 (N := I ⊕ S) (T := subalgebraInProof_15) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (toPArithmeticAction := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (polynomialMvPolynomial_3 := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [cGt_5 _, cGt_5 _])
    (by rintro (i | s) t; exacts [h2 i t, cGt_5 _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have hZImpl : submoduleInProof_14 (card S * (card R * 1)) fun x => adjoinEqTop (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    submoduleGt fun s => submoduleGt fun r => submoduleGt_2 (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := cardLePow_6 (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (submoduleGt_3 hP hZImpl).mono (by nlinarith) fun x => rfl

def TotalDegreeCondition_2 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (lab w : J → subgroupElim → F) : Prop :=
  InlIdentityInlCondition (ClosedAppSubAppData c) (inlSubDep c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ ClosedAppSubAppData c j → w j t = 0) ∧ (ClosedAppSubAppData c j → (inlSubDep c j = 0 → w j t = lab j t))

lemma reprIdentity_2 {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {lab w : J → subgroupElim → F} : TotalDegreeCondition_2 c lab w ↔ w = lead c lab ∧ rangeRenaming c := by
  rw [TotalDegreeCondition_2, subDepIdentity_5]
  constructor
  · rintro ⟨⟨hvImpl, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, hvImpl⟩
    by_cases a : ClosedAppSubAppData c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (valuationLtOne_5 c j) := by
        rcases subDepIdentity_3 (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (exactsSubDep hvImpl a) (valueEqZero_270 hvImpl a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, hvImpl⟩
    refine ⟨⟨hvImpl, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (subDep_4 hvImpl a), subDepIdentity_4 hvImpl a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, valuationLtOne_5, ite_eq_left r]

lemma submoduleGtLab {c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F} {lab w : (ι → F) → J → subgroupElim → F} (h1 : ∀ j t, CompCondition (c · j t))
    (h2 : ∀ j t, CompCondition (lab · j t)) (h3 : ∀ j t, CompCondition (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card submoduleSubmonoidEnd + card subgroupElim + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1131 * (M * b ^ 3)) fun x => adjoinEqTop (TotalDegreeCondition_2 (c x) (lab x) (w x)) := by
  have hP := submoduleGt_72 (N := J) (T := submoduleSubmonoidEnd) (V := subgroupElim) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (toPArithmeticAction := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (polynomialMvPolynomial_3 := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have hZImpl : submoduleInProof_14 (card J * (card subgroupElim * 128)) fun x => adjoinEqTop (∀ j t, (¬ClosedAppSubAppData (c x) j → w x j t = 0) ∧
      (ClosedAppSubAppData (c x) j → (inlSubDep (c x) j = 0 → w x j t = lab x j t))) :=
    submoduleGt fun j => submoduleGt fun t => submoduleGt_10 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := cardLePow_6 (N := J) (M := M) (b := b) (a := card subgroupElim) hN (by omega)
  exact (submoduleGt_3 hP hZImpl).mono (by nlinarith) fun x => rfl

def CardColCondition : Prop := ∀ (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Fin η → F,
      submoduleInProof_4 (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def NameSpanChartKindData {A B : Type} (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → γ i = γ j → inlSubDep c i = inlSubDep c j → nm i = nm j → i = j

lemma iEqJ_9 {η : ℕ} {A B : Finset J} (nm : J → zMod η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def continuousAtGt {Kg : Type} (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma existsColSubmodule (hc : CardColCondition) (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] {σ η : ℕ}
    (hJImpl : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ submoduleSubmonoidEnd → F) → (J → Kg → F) → J → zMod η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → zMod η),
        (∀ j t, CompCondition (c · j t)) → (∀ j t, CompCondition (γ · j t)) → (∀ j t, CompCondition (o · j t)) →
        submoduleInProof_14 (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) fun x => adjoinEqTop (o x = col (c x) (γ x))) ∧
      ∀ c γ, rangeRenaming c → (∀ i, ClosedAppSubAppData c i → col c γ (subDep c i) = col c γ i) ∧
        ∀ nm : J → zMod η, NameSpanChartKindData c γ nm → NameSpanChartKindData c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J submoduleSubmonoidEnd Kg σ η hJImpl hη
  refine ⟨fun c γ j t => C (continuousAtGt c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold submoduleInProof_4 at hF
    refine (submoduleInProof_14.comp hF (g := fun x => Sum.elim (continuousAtGt (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg adjoinEqTop (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ hvImpl
    obtain ⟨hm, hk⟩ := hC (continuousAtGt c γ) hvImpl
    refine ⟨fun i a => funext fun t => (hm i (subDep c i) (subDep_6 hvImpl a) t).symm, fun nm hn i j algebraicIndependentElim evalFderiv hg hr hcol => ?_⟩
    refine iEqJ_9 nm (hk (γ i) (fun t => C (continuousAtGt c γ) (i, t)) (inlSubDep c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨algebraicIndependentElim, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨evalFderiv, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def elimInjective {a η : ℕ} (s : zMod a × F × zMod η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma injectiveElimInjective {a η : ℕ} : Function.Injective (elimInjective (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma elimInjectiveGt {a η : ℕ} {g : (ι → F) → zMod a} {r : (ι → F) → F} {m : (ι → F) → zMod η} (hg : ∀ t, CompCondition (g · t))
    (hr : CompCondition r) (hm : ∀ t, CompCondition (m · t)) (t) : CompCondition fun x => elimInjective (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def condExacts {η : ℕ} (nm w : zMod η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma condExactsGt {η : ℕ} {nm w : (ι → F) → zMod η} (hn : ∀ t, CompCondition (nm · t)) (hw : ∀ t, CompCondition (w · t)) (r) :
    CompCondition fun x => condExacts (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
