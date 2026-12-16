module
public import P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2
public import P.Framework.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def SubmoduleElimCondition_2 {ι κ : Type} (TwoFamGenSymData : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → submoduleInProof_3, SubmoduleValCondition s Φ ∧ ∀ x, TwoFamGenSymData x → ∀ b, Φ (Sum.elim x b) = adjoinEqTop (b = g x)

variable {ι κ μ : Type} {TwoFamGenSymData : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma submoduleInProof_4.on (h : submoduleInProof_4 s a) : SubmoduleElimCondition_2 TwoFamGenSymData s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma SubmoduleElimCondition_2.le {a' : (ι → F) → κ → F} (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (hs : s ≤ s') (e : ∀ x, TwoFamGenSymData x → a' x = a x) :
    SubmoduleElimCondition_2 TwoFamGenSymData s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, submoduleInProof_27 hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma SubmoduleElimCondition_2.ext (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) {Ψ : (κ ⊕ μ → F) → submoduleInProof_3} (h' : SubmoduleValCondition s' Ψ)
    (e : ∀ x, TwoFamGenSymData x → ∀ b, Ψ (Sum.elim (a x) b) = adjoinEqTop (b = g x)) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    submoduleInProof_14.mul (submoduleGt_5 hΦ _) (submoduleGt_5 h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [oneIdentity_2 h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact propextExactsEq ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [valueEqZero_9 h2, zero_mul, valueEqZero_9]
    rintro rfl; exact h2 rfl

lemma SubmoduleElimCondition_2.addGtElim (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) {f : (κ → F) → μ → F} (h' : submoduleInProof_4 s' f) (e : ∀ x, TwoFamGenSymData x → g x = f (a x)) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma SubmoduleElimCondition_2.proj [Fintype κ] [Fintype μ] (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (r : μ → κ) :
    SubmoduleElimCondition_2 TwoFamGenSymData (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := submoduleCard (B := κ) (submoduleInProof_14.mul (submoduleGt_5 hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (submoduleGt_8 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sumIdentity_4 (a x) fun b => (adjoinEqTop (c = fun k => b (r k)) : submoduleInProof_3))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma SubmoduleElimCondition_2.submoduleFrame_4 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : SubmoduleElimCondition_2 TwoFamGenSymData s a)
    (matrixInProof_58 : (κ → F) → Q → K → F) (detBound : (κ → F) → D → K → F) (vandermondeEqProd : (κ → F) → D → V → F)
    (lq : ∀ j k, CompCondition (matrixInProof_58 · j k)) (ld : ∀ j k, CompCondition (detBound · j k)) (lv : ∀ j k, CompCondition (vandermondeEqProd · j k))
    {key : Z → K → F} (hkeyImpl : key.Injective) (val : (ι → F) → Z → V → F) (isAlgebraicIff : (ι → F) → Q → Z)
    (cardIdentityEqZero : (ι → F) → D → Z) (e1 : ∀ x, TwoFamGenSymData x → ∀ j, matrixInProof_58 (a x) j = key (isAlgebraicIff x j))
    (e2 : ∀ x, TwoFamGenSymData x → ∀ j, detBound (a x) j = key (cardIdentityEqZero x j) ∧ vandermondeEqProd (a x) j = val x (cardIdentityEqZero x j))
    (e3Impl : ∀ x, TwoFamGenSymData x → ∀ j, ∃ d, cardIdentityEqZero x d = isAlgebraicIff x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (isAlgebraicIff x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => adjoinEqTop (∀ j j' : Q ⊕ D,
      Sum.elim (matrixInProof_58 fun i => y (.inl i)) (detBound fun i => y (.inl i)) j =
        Sum.elim (matrixInProof_58 fun i => y (.inl i)) (detBound fun i => y (.inl i)) j' →
      Sum.elim (fun (jjImpl : Q) v => y (.inr (jjImpl, v))) (vandermondeEqProd fun i => y (.inl i)) j =
        Sum.elim (fun (jjImpl : Q) v => y (.inr (jjImpl, v))) (vandermondeEqProd fun i => y (.inl i)) j')) ?_ ?_
  · refine submoduleInProof_27 (consMvPolynomial _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).supportEqAlgebraMap _
      · exact (ld j k).supportEqAlgebraMap _
    · rintro (j | j) k
      · exact CompCondition.existsArithmeticAbelianHeights _
      · exact (lv j k).supportEqAlgebraMap _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (matrixInProof_58 (a x)) (detBound (a x)) j = key (Sum.elim (isAlgebraicIff x) (cardIdentityEqZero x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply propextExactsEq
    simp only [Sum.elim_inl, Sum.elim_inr, hz, hkeyImpl.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := e3Impl x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') hjj <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at hjj ⊢ <;> rw [hjj]

lemma SubmoduleElimCondition_2.evalDistinctElim [Fintype μ] (h : SubmoduleElimCondition_2 TwoFamGenSymData s g) (hG : submoduleInProof_4 s' fun x (_ : Unit) => adjoinEqTop (TwoFamGenSymData x)) :
    submoduleInProof_4 (1 + (s' + (10 * s + 10 * card μ))) fun x k => adjoinEqTop (TwoFamGenSymData x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := submoduleInProof_4.use (hG.supportEqAlgebraMap (Sum.inl : ι → ι ⊕ μ))
    (submoduleIdentity_8 (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (CompCondition.existsArithmeticAbelianHeights _) (submoduleGt_5 hΦ Sum.inl)
      (submoduleGt_8 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
        (fun _ => CompCondition.const _)))
  refine submoduleInProof_40 (submoduleInProof_27 H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : TwoFamGenSymData fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, oneIdentity_2 hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, valueEqZero_9 hg, zero_mul]
    rfl

lemma submoduleInProof_4.submoduleGtAct_4 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, CompCondition (act · j))
    (hJImpl : card J < 2 ^ w) : submoduleInProof_4 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => adjoinEqTop (wt (act x) ≤ n) := by
  have hct : ∀ x t, addBound_2 (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using hJImpl)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := submoduleGt_6 (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, normedFieldEqNorm (fun i => z (.inr (t, i))) = addBound_2 (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ normedFieldEqNorm (fun i => z (.inr (Fin.last _, i))) < normedFieldEqNorm (valuationLeOne w (min n (card J))) ∨
        normedFieldEqNorm (fun i => z (.inr (Fin.last _, i))) = normedFieldEqNorm (valuationLeOne w (min n (card J))) ∧ (1 : F) = 1))
    (submoduleGt_3 (submoduleGtAddBound (fun j => (ha j).supportEqAlgebraMap _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _)
      (submoduleSubmoduleGt_5.submoduleGt_7 w (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.const _) (CompCondition.const _) (CompCondition.existsArithmeticAbelianHeights _)))
    (fun (y : ι ⊕ Unit → F) tiImpl => valuationLeOne w (addBound_2 (act (fun i => y (.inl i)) · = 1) tiImpl.1) tiImpl.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => adjoinEqTop (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine submoduleInProof_27 H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, normedFieldEqNorm (fun i => b (t, i)) = addBound_2 (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun tiImpl => valuationLeOne w (addBound_2 (act (fun i => y (.inl i)) · = 1) tiImpl.1) tiImpl.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← aIdentity_2 (H t)]
      · rintro rfl t; exact kIdentity (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : normedFieldEqNorm (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, addBoundIdentity]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, kIdentity ((min_le_right _ _).trans_lt hJImpl), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [oneIdentity_2 hp]; exact h2.mpr hp
      · rw [valueEqZero_9 hp]
        rcases aIdentity_3 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), pIff]

lemma submoduleInProof_4.algebIdentity [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {lab : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    submoduleInProof_4 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ LevelReduction.ValuationCondition σ lab fun r => x (e r)) := by
  classical
  let repEqZero : Fin k × Bool → Type := fun finValuation => {r : R // lab r = some (i₀ + finValuation.1, finValuation.2)}
  have hR : ∑ finValuation, card (repEqZero finValuation) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have hCardEqCardLeOfEmbedding : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : submoduleInProof_4 (∑ finValuation, 20 * (card (repEqZero finValuation) + 1) * (w + 1))
      fun x (finValuation : Fin k × Bool) => adjoinEqTop (wt (fun r : repEqZero finValuation => x (e r.1)) ≤ σ) := by
    refine submoduleInProof_40 (submoduleInProof_14.prodMemCard fun finValuation => submoduleGt_5 (submoduleInProof_4.submoduleGtAct_4 (J := repEqZero finValuation) σ (act := fun x r => x (e r.1))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr finValuation)) fun y => ?_
    rw [prodIdentity]
    exact propextExactsEq ⟨fun h finValuation => funext fun _ => congrFun h finValuation, fun h => funext fun finValuation => congrFun (h finValuation) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun finValuation => 1 + z (.inr finValuation)
  have h2 := submoduleInProof_4.submoduleGtAct_4 0 (act := act') (w := w) (by
      rintro (p | finValuation)
      · exact (CompCondition.existsArithmeticAbelianHeights (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (CompCondition.existsArithmeticAbelianHeights (Sum.inr finValuation)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := submoduleInProof_4.use (h1.supportEqAlgebraMap (Sum.inl : ι → ι ⊕ Unit)) (submoduleGt_5 h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have hcnt : ∀ (κ : R → F) (finValuation : Fin k × Bool),
      logLeFinrank lab κ (i₀ + finValuation.1, finValuation.2) = wt (fun r : repEqZero finValuation => κ r.1) := by
    intro κ finValuation
    unfold logLeFinrank wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have hValueNonneg_64 : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have h01Impl : ∀ P : Prop, ¬ (1 + (adjoinEqTop P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [oneIdentity_2 hP]; simp only [hP, iff_true]; decide
    · rw [valueEqZero_9 hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun finValuation => adjoinEqTop (wt (fun r : repEqZero finValuation => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ LevelReduction.ValuationCondition σ lab fun r => x (e r)) := by
    intro x
    rw [hValueNonneg_64, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, h01Impl]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases aIdentity_3 (x p) with h | h <;> simp [hp, h]
    · unfold LevelReduction.ValuationCondition
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (hcnt (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold logLeFinrank; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H finValuation; exact (hcnt (fun r => x (e r)) finValuation).symm.trans_le (H _)
  refine submoduleInProof_40 (submoduleInProof_27 H ?_) fun y => ?_
  · have hs : ∑ finValuation, 20 * (card (repEqZero finValuation) + 1) * (w + 1) = 20 * (∑ finValuation, card (repEqZero finValuation) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans hCardEqCardLeOfEmbedding), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply propextExactsEq
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun finValuation => adjoinEqTop ((wt fun r : repEqZero finValuation => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun finValuation => adjoinEqTop ((wt fun r : repEqZero finValuation => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, propextExactsEq (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end ArithmeticProofFramework.DyadicCycleBound
