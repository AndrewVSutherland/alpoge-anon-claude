module

public import P.Framework.DyadicCycleBound.MatchingTransfer.MaskCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : AddMonoidAlgebraData} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3}
  {c : J → Option (Bool × Fin τ) → F}

def submoduleMatrix_23.matrixInProof_19 (C : submoduleMatrix_23 π) (α : J × submoduleInProof_25 (Bool ⊕ R) → F) (r : J × Bool) (μ : submoduleInProof_75 (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    adjoinEqTop (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def submoduleMatrix_23.submoduleInProof_367 (C : submoduleMatrix_23 π) (A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3)
    (α : J × submoduleInProof_25 (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : submoduleInProof_3 :=
  ∑ μ, (adjoinEqTop (C.matrixInProof_19 α r μ) * if C.fderivIdentityInl r = r then 1 else adjoinEqTop (C.matrixInProof_19 α (C.fderivIdentityInl r) μ)) *
    C.mvPolynomialEqAeval A X r μ
def dimInProof (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × submoduleInProof_25 (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma inlIdentity_59 (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π)
    (α : J × submoduleInProof_25 (Bool ⊕ R) → F) (x) :
    ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (inlGt e₁ e₂ e₃ A c x y * PrImpl y) =
      adjoinEqTop (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.InlCondition, C.submoduleInProof_367 A α (matrixInProof_73 x v) r := by
  refine (idealGtRep e₁ e₂ e₃ hk h2 h C x fun y => adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.InlCondition → submoduleInProof_75 (Bool ⊕ R) w → F,
      (adjoinEqTop (∀ j, C.idealInProof e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : submoduleInProof_3) =
        adjoinEqTop (∀ j b, c j none = α (j, .inl b)) * adjoinEqTop (∀ p, C.matrixInProof_19 α p (μ (C.rep p))) := fun μ => by
    rw [mulIdentity_11]
    exact propextExactsEq (by
      simp only [submoduleMatrix_23.matrixInProof_19, submoduleMatrix_23.idealInProof, Prod.forall, Sum.forall, inlIdentity_34, inrEqElim e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.InlCondition → submoduleInProof_75 (Bool ⊕ R) w → F, (adjoinEqTop (∀ p, C.matrixInProof_19 α p (μ (C.rep p))) : submoduleInProof_3) =
      ∏ r : C.InlCondition, (adjoinEqTop (C.matrixInProof_19 α r (μ r)) *
        if C.fderivIdentityInl r = r then 1 else adjoinEqTop (C.matrixInProof_19 α (C.fderivIdentityInl r) (μ r))) :=
    fun μ => by
      rw [← prodIdentity, prod_pair C.conjIdentity]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.repIdentity_7, C.repEqR]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, submoduleMatrix_23.submoduleInProof_367]
  refine congrArg (adjoinEqTop (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sumIdentity_8 fun (r : C.InlCondition) μ => adjoinEqTop (C.matrixInProof_19 α r μ) *
    ((if C.fderivIdentityInl r = r then 1 else adjoinEqTop (C.matrixInProof_19 α (C.fderivIdentityInl r) μ)) * C.mvPolynomialEqAeval A (matrixInProof_73 x v) r μ)

lemma condEqOne (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) {r : J × Bool} (n : C.fderivIdentityInl r ≠ r) (b : Bool) :
    c (cond b (C.fderivIdentityInl r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.iffExtIffConjIdentity r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, submoduleMatrix_23.fderivIdentityInl, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × submoduleInProof_25 (Bool ⊕ R) → F}
  {r : J × Bool}

lemma cutOutInWeightGtSubmodule_2 (C : submoduleMatrix_23 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.fderivIdentityInl r) q) = t) :
    CutOutInWeightImpl sd 0 fun z => C.submoduleInProof_367 A α (fun p q => z (vr p q)) r := by
  refine CutOutInWeightImpl.detLog t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.fderivIdentityInl r) q) = z' (vr (C.fderivIdentityInl r) q) := fun q => H _ (h1 q)
  simp only [submoduleMatrix_23.submoduleInProof_367, submoduleMatrix_23.mvPolynomialEqAeval, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma cutOutInWeightGtSubmodule_6 (hValuePos_30 : 0 ≤ γ) (C : submoduleMatrix_23 π) (n : C.fderivIdentityInl r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeightImpl sd (dimInProof c (card L) w γ α r) fun z => C.submoduleInProof_367 A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.iffExtIffConjIdentity r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have hvImpl : ∀ z : Λ → F, C.submoduleInProof_367 A α (fun p q => z (vr p q)) r =
        adjoinEqTop (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [submoduleMatrix_23.submoduleInProof_367, submoduleMatrix_23.mvPolynomialEqAeval, submoduleMatrix_23.matrixInProof_19, n, hs, ha, ← mulIdentity_11]
    have finsuppStrictBound : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have w1Impl : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((CutOutInWeightImpl.inlMemInr fun i => CutOutInWeightImpl.cutOutInWeightGt (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [hvImpl, ← prodIdentity]
    by_cases hc : c r.1 none = 1 <;> simp [dimInProof, finsuppStrictBound, w1Impl, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine CutOutInWeightImpl.aevalIff.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [valueEqZero_9 (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma cutOutInWeightGtSubmodule_3 (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (n : C.fderivIdentityInl r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.fderivIdentityInl r) r) q) = q.1) :
    CutOutInWeightImpl sd (dimInProof c (card L) w γ α r + dimInProof c (card L) w γ α (C.fderivIdentityInl r))
      fun z => C.submoduleInProof_367 A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.iffExtIffConjIdentity r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, q1Impl⟩ := hQ
    have isCoprimeAlgebraMap_2 : ∀ μ : submoduleInProof_75 (Bool ⊕ R) w → F,
        (C.matrixInProof_19 α r μ ∧ C.matrixInProof_19 α (C.fderivIdentityInl r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [submoduleMatrix_23.matrixInProof_19, submoduleMatrix_23.fderivIdentityInl, n', n'', ne_eq, not_false_eq_true, oneIdentity_4, one_mul, q0, q1Impl,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have hvalImpl : ∀ X : J × Bool → Bool × L → F, C.submoduleInProof_367 A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.fderivIdentityInl r) r))) := fun X => by
      simp only [submoduleMatrix_23.submoduleInProof_367, submoduleMatrix_23.mvPolynomialEqAeval, n, ↓reduceIte, mulIdentity_11, isCoprimeAlgebraMap_2]
      rw [inlEqSum]
      simp only [Sum.elim_inl, ← mul_sum]
      exact sumIdentity_4 _ _
    have c0 : c r.1 none = 1 := condEqOne hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := condEqOne hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).supportEqAlgebraMap (flagInProof_2 := sd) (fun q => vr (cond q.1 (C.fderivIdentityInl r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => hvalImpl fun p q => z (vr p q)
    simp [dimInProof, submoduleMatrix_23.fderivIdentityInl, c0, c1, q0, q1Impl, wo, hvImpl]
    ring
  · refine CutOutInWeightImpl.aevalIff.congr fun z => ?_
    simp only [submoduleMatrix_23.submoduleInProof_367, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [mulIdentity_11, valueEqZero_9, zero_mul]
    rintro ⟨h1, h2⟩
    have g0Impl : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', submoduleMatrix_23.fderivIdentityInl] using (h2 o).symm
    have singleIdentity : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => g0Impl (some j)
    exact hQ ⟨fun o => (g0Impl o).trans (by rw [singleIdentity]), fun o => (g1 o).trans (by rw [singleIdentity])⟩
end

lemma cutOutInWeightGtInlCondition (hk : card J ≤ 2 ^ k) (hValuePos_30 : 0 ≤ γ) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π)
    (C : submoduleMatrix_23 π) (α : J × submoduleInProof_25 (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeightImpl (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, dimInProof c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.InlCondition, C.submoduleInProof_367 A α (matrixInProof_73 x v) r := by
  obtain ⟨vr, hVrEqExp⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have hsdImpl : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [hVrEqExp]
    cases b <;> cases t <;> cases s <;> simp
  have inlInProof_59 : ∀ x v, matrixInProof_73 x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [matrixInProof_73, hVrEqExp]; split_ifs <;> rfl
  have hb : ∀ r : C.InlCondition, CutOutInWeightImpl (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then dimInProof c (card L) w γ α r +
        (if C.fderivIdentityInl r = r then 0 else dimInProof c (card L) w γ α (C.fderivIdentityInl r)) else 0)
      fun z => C.submoduleInProof_367 A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.fderivIdentityInl r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact cutOutInWeightGtSubmodule_6 hValuePos_30 C n fun q => by rw [hsdImpl, if_pos ht]
      · rw [if_neg ht]
        exact cutOutInWeightGtSubmodule_2 C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [hsdImpl, if_neg ht]) fun q => by rw [n, hsdImpl, if_neg ht]
    · have a0 : c r.1.1 none = 1 := condEqOne hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := condEqOne hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine cutOutInWeightGtSubmodule_3 h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [hsdImpl, submoduleMatrix_23.fderivIdentityInl, a0, a1]
      · rw [if_neg ht]
        exact cutOutInWeightGtSubmodule_2 C (t := r.1.2) (fun q => by simp [hsdImpl, ht, a0])
          fun q => by simp [hsdImpl, submoduleMatrix_23.fderivIdentityInl, ht, a1]
  refine ((CutOutInWeightImpl.mprInProof (fun q : J × L => decide (c q.1 none = 1) && !s) (CutOutInWeightImpl.inlMemInr hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [inlInProof_59]
  have hsum : ∑ j, dimInProof c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then dimInProof c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.conjIdentity]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.fderivIdentityInl r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.fderivIdentityInl r = r <;> simp [ht, n, hm]

theorem cutOutInWeightGtInl (hk : card J ≤ 2 ^ k) (hValuePos_30 : 0 ≤ γ) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π)
    (α : J × submoduleInProof_25 (Bool ⊕ R) → F) :
    CutOutInWeightImpl (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (inlGt e₁ e₂ e₃ A c x y * PrImpl y) := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  refine CutOutInWeightImpl.congr ?_ fun x => inlIdentity_59 e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [oneIdentity_2 hl, one_mul]
    have logLeFinrank : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have w2Impl : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [logLeFinrank, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have submoduleExpSym : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [logLeFinrank, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, dimInProof c (card L) w γ α (j, false) + ∑ j, dimInProof c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [logLeFinrank (c · none), w2Impl, submoduleExpSym, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [dimInProof]; ring
    have := mul_nonneg hValuePos_30 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, dimInProof c (card L) w γ α (j, false) ≤ ∑ j, dimInProof c (card L) w γ α (j, true)
    · exact (cutOutInWeightGtInlCondition hk hValuePos_30 h hc C α false).mono (by linarith)
    · exact (cutOutInWeightGtInlCondition hk hValuePos_30 h hc C α true).mono (by linarith)
  · simp only [valueEqZero_9 hl, zero_mul]
    exact CutOutInWeightImpl.aevalIff
end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
