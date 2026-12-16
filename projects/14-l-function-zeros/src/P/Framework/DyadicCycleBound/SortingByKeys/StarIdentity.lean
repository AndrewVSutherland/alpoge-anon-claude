module
public import P.Framework.DyadicCycleBound.SortingByKeys.CharTwoMid
public import P.Framework.DyadicCycleBound.SortingByKeys.Extend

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

variable {T η : ℕ} {ι submoduleSubmonoidEnd Kv : Type}

lemma cardEqPow_10 : card (encodeBoundElim_2 T η) = 2 ^ T * 2 ^ η := by
  simp
lemma cardEqPow_16 : card (encodeBoundElim T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma inlGt_5 {ι B : Type} {f : (ι → F) → F} (h : CompCondition f) : CompCondition fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma inrGt_18 {ι B : Type} (b : B) : CompCondition fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma cGt_5 {ι : Type} [Nonempty ι] (a : F) : CompCondition fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace MatrixMvPolynomialMatrixZeroLocus
variable (G : MatrixMvPolynomialMatrixZeroLocus T η) {m : (ι → F) → encodeBoundElim_2 T η → zMod η}
lemma elimBindGt (hm : ∀ i t, CompCondition (m · i t)) (s i t) : CompCondition fun x => G.elimBind s (m x) i t :=
  (hm i t).map (· + G.zMemRange s i.1 t)
lemma midGt [Nonempty ι] (hm : ∀ i t, CompCondition (m · i t)) (i t) : CompCondition fun x => G.mid (m x) i t := by
  simp only [midIdentity_7]
  exact CompCondition.diteTrueDiteFalseGt (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def starIdentity (col : (encodeBoundElim_2 T η → zMod T) → encodeBoundElim_2 T η → zMod η) (s : Bool) : encodeBoundElim_2 T η → zMod η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma submoduleGtValuationBound (hc : CardColCondition) (submoduleSubmonoidEnd : Type) [Fintype submoduleSubmonoidEnd] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) → Bool → encodeBoundElim_2 T η → zMod η, (∀ c, rangeRenaming c → G.SubringLamCondition c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (o : (ι → F) → Bool → encodeBoundElim T η → Option (Bool × Fin η) → F),
      (∀ j t, CompCondition (c · j t)) → (∀ s p t, CompCondition (o · s p t)) →
      submoduleInProof_14 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card submoduleSubmonoidEnd + T) ^ 5) fun x => adjoinEqTop (o x = G.valuationBound_20 (c x) (m (c x)) ∧ rangeRenaming (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := existsColSubmodule hc (encodeBoundElim_2 T η) submoduleSubmonoidEnd (Fin T) (σ := 2 * T) (η := η)
    (by rw [cardEqPow_10, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have hok : ∀ c, rangeRenaming c → G.SubringLamCondition c (G.starIdentity (col c)) := by
    intro c hvImpl
    have h0 : NameSpanChartKindData c Prod.fst (col c Prod.fst) :=
      (hcol c _ hvImpl).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ hvImpl).1 i a
    · exact (hcol c _ hvImpl).1 i a
    · exact h0
    · exact (hcol c _ hvImpl).2 _ (G.midElimBind h0)
  refine ⟨fun c => G.starIdentity (col c), hok, ?_⟩
  intro ι c o hclImpl differentiableAtGtTop
  have : Nonempty ι := let ⟨i, _⟩ := hclImpl 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × encodeBoundElim_2 T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.elimBind true (G.starIdentity (col (c x)) true)) b.2.1 b.2.2) fun s => G.starIdentity (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, CompCondition fun y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => inlGt_5 (hclImpl j t)
  have hm : ∀ s i t, CompCondition fun y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => inrGt_18 _
  have hsrc : ∀ s j t, CompCondition fun y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F =>
      G.numMemSpan (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact cGt_5 _
    · exact G.midGt (m := fun (y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have hCompCondition : ∀ s i t, CompCondition fun y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F =>
      G.elimBind s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.elimBindGt (m := fun (y : ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := submoduleGt (ι := (ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.numMemSpan (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := submoduleGtLab (ι := (ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card submoduleSubmonoidEnd + T))
    (c := fun y => c fun i => y (.inl i)) (lab := fun y => G.elimBind true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (hCompCondition true) (fun i t => inrGt_18 _)
    (by rw [cardEqPow_10]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have H3Impl := submoduleGt (ι := (ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η))) (J := Bool) fun s => submoduleGtAct_2 (ι := (ι ⊕ (Option Bool × encodeBoundElim_2 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card submoduleSubmonoidEnd + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.evalEqUniv (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => condExacts (cond s (G.elimBind false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    elimInjective (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => elimInjectiveGt (hsrc s i) (hc' i _) (hCompCondition s i))
    (fun i r => condExactsGt (fun t => by cases s; exacts [cGt_5 _, hCompCondition false i t]) (fun t => inrGt_18 _) r)
    (fun p t => inlGt_5 (differentiableAtGtTop s p t)) (le_of_eq (by rw [cardEqPow_10, cardEqPow_16]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := submoduleGt_6 (q := fun x => o x = G.valuationBound_20 (c x) (G.starIdentity (col (c x))) ∧ rangeRenaming (c x)) (H1.depGt (H2.depGt H3Impl)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card submoduleSubmonoidEnd + T + 2 * T + 1 ≤ 4 * (card submoduleSubmonoidEnd + T) := by omega
    have h5 : (card submoduleSubmonoidEnd + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card submoduleSubmonoidEnd + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card submoduleSubmonoidEnd + T) ^ 3 ≤ (card submoduleSubmonoidEnd + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card submoduleSubmonoidEnd + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card submoduleSubmonoidEnd + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have ackBound_2 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at ackBound_2 a3 a1 ⊢
    generalize (card submoduleSubmonoidEnd + T + 2 * T + 1) ^ 5 = Z at ackBound_2 ⊢
    generalize (card submoduleSubmonoidEnd + T) ^ 5 = X at ackBound_2 a3 a1 ⊢
    generalize (card submoduleSubmonoidEnd + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, hLdNonneg, hscImpl⟩
    obtain ⟨hw, hvImpl⟩ := reprIdentity_2.1 hLdNonneg
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.starIdentity (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.starIdentity (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.elimBind true (G.starIdentity (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.elimBind true (G.starIdentity (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, hvImpl⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := hscImpl s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (actIffOut injectiveElimInjective fun i j a a' e => (hok _ hvImpl).rowInjective s i j a a' e).1 hs
  · rintro ⟨rfl, ho, hvImpl⟩
    refine ⟨fun s => by cases s <;> rfl, reprIdentity_2.2 ⟨rfl, hvImpl⟩, fun s => ?_⟩
    refine (actIffOut injectiveElimInjective fun i j a a' e => (hok _ hvImpl).rowInjective s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
