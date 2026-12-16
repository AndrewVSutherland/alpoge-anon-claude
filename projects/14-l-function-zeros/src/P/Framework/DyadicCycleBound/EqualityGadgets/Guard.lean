module
public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

section equivFinInProof_7
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def existsMvPolynomialAeval (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma addEqEquivFin (w : I → ℕ) (i : I) :
    existsMvPolynomialAeval w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [existsMvPolynomialAeval, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma addBound_259 (h : Fintype.equivFin I i < Fintype.equivFin I i') : existsMvPolynomialAeval w i + w i ≤ existsMvPolynomialAeval w i' := by
  rw [addEqEquivFin, existsMvPolynomialAeval]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma addLeSum_2 (w : I → ℕ) (i : I) : existsMvPolynomialAeval w i + w i ≤ ∑ i, w i := by
  rw [addEqEquivFin]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma iIdentity_7 (hk : k < w i) (hk' : k' < w i') (h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := addBound_259 (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := addBound_259 (w := w) h'; omega

lemma addEqS (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ existsMvPolynomialAeval w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨existsMvPolynomialAeval w a.1 + a.2, by have := addLeSum_2 w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k' := congrArg Fin.val h
    obtain rfl := iIdentity_7 k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end equivFinInProof_7

variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def cardBound (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma cardBoundIdentity {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : cardBound en sl θ v (p, sl a) = θ a p := by
  simp [cardBound, h, hi.extend_apply]

lemma submoduleCompletionIdentity {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → submoduleInProof_3) : ∑ θ : S → P → 𝓦.W, Φ (cardBound en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, adjoinEqTop (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        adjoinEqTop (submoduleCompletion en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → cardBound en sl θ v s = 0 := by
    intro θ v s hs
    unfold cardBound
    split_ifs with hvImpl
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨hvImpl, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, submoduleCompletion en (fun _ => M) (cardBound en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [cardBoundIdentity hi θ ⟨false, rfl⟩, cardBoundIdentity hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (cardBound en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [cardBoundIdentity hi θ ⟨false, rfl⟩, cardBoundIdentity hi θ' ⟨false, rfl⟩] at this
  · by_contra hNeInProof
    have h1 := prodIdentityIndep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof))
    have h2 := prodIdentityIndep (right_ne_zero_of_mul hNeInProof)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [cardBoundIdentity hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [oneIdentity_2 (h0 θ), oneIdentity_2 (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def evalEqUniv (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma rowIdentity_6 {n : ℕ} (h : n < z) : (evalEqUniv z n : ℕ) = n := by
  simp [evalEqUniv, Nat.mod_eq_of_lt h]

def submoduleInProof_188 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → submoduleInProof_3) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : submoduleInProof_3 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, evalEqUniv z (o + q.2))) else 1

lemma relativeInequalityAtSubmodule (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → submoduleInProof_3} (hA : ∀ v, 𝓦.RelativeInequalityAt _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.RelativeInequalityAt (Λ ⊕ P × Fin z) (submoduleInProof_188 eg A on o v) := by
  unfold submoduleInProof_188
  split_ifs
  · exact ZeroRelativeInequalityAtSubmodule.comp (hA v) _
  · exact 𝓦.coeffEqSupport 1 (.inr rfl)

lemma submoduleGt_27 (eg : V → E → P) (equivFinInProof_5 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → submoduleInProof_3) (hA : ∀ i v, 𝓦.RelativeInequalityAt _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (cardInProof_128 : M ≤ z) :
    RelativeInequalityAtElimCondition (card V * (card P * M + subgroupEquivEval on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, existsMvPolynomialAeval wd i + wd i ≤ M := fun i => hM ▸ addLeSum_2 wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => evalEqUniv z (existsMvPolynomialAeval wd a.1.1 + a.2)
  have hslImpl : ∀ a, (sl a : ℕ) = existsMvPolynomialAeval wd a.1.1 + a.2 := fun a => rowIdentity_6 (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [hslImpl] at h
    obtain rfl : i = i' := Subtype.ext (iIdentity_7 (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [hslImpl]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := addEqS (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [hslImpl]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => relativeInequalityAtSubmodule eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, subgroupEquivEval (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [sumIdentity_30]
      calc _ ≤ ∑ p : P, subgroupEquivEval (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => candLe fun j h => h.2
        _ = card P * M := by simp [depIdentity_3, Fin.card_filter_val_lt, min_eq_right cardInProof_128]
    have ho : ∀ v, subgroupEquivEval (fun i => submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v ≠ 1) ≤ subgroupEquivEval on := fun v =>
      candLe fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + subgroupEquivEval on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v (Sum.elim (x v) (cardBound en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [submoduleInProof_188, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact cardBoundIdentity hi θ (equivFinInProof_5 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, adjoinEqTop (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v (Sum.elim (x v) (y v))) *
              adjoinEqTop (submoduleCompletion en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, ArithmeticProofFramework.DyadicCycleBound.prodIdentity, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v (Sum.elim (x v) (cardBound en sl θ v)) :=
          (submoduleCompletionIdentity hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          prodEqSum_2 (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma RelativeInequalityAtElimCondition.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → submoduleInProof_3} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → submoduleInProof_3} (h : RelativeInequalityAtElimCondition N en n g cl lv op) (supportLeLog : I → Prop) :
    RelativeInequalityAtElimCondition (N + card V * subgroupEquivEval supportLeLog) en n (fun x => adjoinEqTop (∀ i, ¬ supportLeLog i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => adjoinEqTop (¬ supportLeLog i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.coeffEqSupport (adjoinEqTop (¬ supportLeLog i)) ?_
      by_cases hb : supportLeLog i <;> simp [adjoinEqTop, hb]
  · dsimp only
    have hb : ∀ v, subgroupEquivEval (fun c : C ⊕ I => c.elim (op v) (fun i _ => adjoinEqTop (¬ supportLeLog i)) ≠ 1) ≤
        subgroupEquivEval (op v · ≠ 1) + subgroupEquivEval supportLeLog := fun v => by
      rw [inlIdentity_13]
      exact Nat.add_le_add_left (candLe fun i hi => by_contra fun hb => hi (funext fun _ => by simp [adjoinEqTop, hb])) _
    calc _ ≤ ∑ v, (subgroupEquivEval (lv v) + subgroupEquivEval (op v · ≠ 1) + subgroupEquivEval supportLeLog) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      ArithmeticProofFramework.DyadicCycleBound.prodIdentity, forall_const]
    ring

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
