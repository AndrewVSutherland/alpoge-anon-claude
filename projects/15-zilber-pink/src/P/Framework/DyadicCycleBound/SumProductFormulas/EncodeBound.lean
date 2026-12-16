module
public import P.Framework.DyadicCycleBound.SumProductFormulas.InlGt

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

namespace CompUnusedVariablesTheory_2
open LevelReduction
variable [Val] {ι J J' R submoduleSubmonoidEnd P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma submoduleGt_88 {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, submoduleInProof_14 (s j) fun x => adjoinEqTop (p j x)) :
    submoduleInProof_14 (∑ j, s j) fun x => adjoinEqTop (∀ j, p j x) := by
  exact (submoduleInProof_14.prodMemCard h).mono le_rfl fun x => prodIdentity _

lemma sumGtProd_2 {s : J → ℕ} {Θ : J → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, subalgebraInProof_7 (s j) (Θ j)) :
    subalgebraInProof_7 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, subalgebraInProof_7 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (matrixInProof_12.loc (oneGt (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact submoduleArg (matrixInProof_12.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma submoduleGt_70 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o) :
    submoduleInProof_14 (5 * card J + 1) fun x => adjoinEqTop (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := submoduleSubmoduleGt_5.submoduleGt_7 (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.CompCondition.const 0) (fun i => ha _) (Comp.CompCondition.const 0) ho
  refine submoduleInProof_40 H fun x => propextExactsEq (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), normedFieldEqNorm b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← injectiveInProof.eq_iff, show normedFieldEqNorm (fun _ : Fin _ => (0 : F)) = 0 by simp [sumIdentity]]
  rw [show normedFieldEqNorm (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (aIdentity_3 _).resolve_left hj⟩

lemma submoduleGt_94 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ w) : submoduleInProof_14 (1006 * (card J + w + 1)) fun x => adjoinEqTop (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) hJImpl
  have hW := submoduleGt_15 (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).supportEqAlgebraMap _) (fun i => Comp.CompCondition.existsArithmeticAbelianHeights _)
  have hC := submoduleSubmoduleGt_5.submoduleGt_7 w (ι := ι ⊕ Fin w) (a := fun _ => valuationLeOne w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.CompCondition.const _)
    (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (Comp.CompCondition.const 0) (ho.supportEqAlgebraMap _)
  have H := submoduleGt_6 (q := fun x => o x = 1 ↔ σ < wt (a x)) (submoduleGt_3 hW hC) (fun x => valuationLeOne w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx hJImpl
      show (normedFieldEqNorm b = wt (a x) ∧ (o x = 1 ↔ normedFieldEqNorm (valuationLeOne w (min σ (card J))) < normedFieldEqNorm b ∨
        normedFieldEqNorm (valuationLeOne w (min σ (card J))) = normedFieldEqNorm b ∧ (0 : F) = 1)) ↔ _
      simp only [kIdentity hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨aIdentity_2 h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨kIdentity hw, h2.trans ?_⟩
        rw [kIdentity hw]; omega
  exact submoduleInProof_27 H (by simp only [Fintype.card_fin]; omega)

def toLinearMapToAddMonoidHom (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev ZModTailDistSigData (lab : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // lab r = some j}

variable {lab : R → Option (ℕ × Bool)}
lemma cardIdentity_16 (κ : R → F) (j) : logLeFinrank lab κ j = wt fun r : ZModTailDistSigData lab j => κ r := by
  simp only [logLeFinrank, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => lab r = some j) (fun r => κ r = 1))).symm
lemma cardBound_171 : ∑ j : Fin k × Bool, card (ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : toLinearMapToAddMonoidHom i₀ i = toLinearMapToAddMonoidHom i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [toLinearMapToAddMonoidHom, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma labEqJ (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, logLeFinrank lab κ j = 0) ∨ ∃ i : Fin k × Bool, toLinearMapToAddMonoidHom i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [logLeFinrank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma valuationConditionIffLab (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ ValuationCondition σ lab κ ↔ ∃ i : Fin k × Bool, σ < logLeFinrank lab κ (toLinearMapToAddMonoidHom i₀ i) := by
  simp only [ValuationCondition, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases labEqJ hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma labIff_3 (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases labEqJ hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma distBoundLeN {σ₁ N : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) : distBound_5 (fun q => ¬ ValuationCondition σ₁ lab (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * distBound_5 (fun q => ¬ ValuationCondition σ₁ lab (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) := by
    unfold distBound_5
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ ValuationCondition σ₁ lab (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (valuationConditionIffLab hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma submoduleGtValuationCondition [Nonempty ι] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, CompCondition (κ · r)) (ho : CompCondition o) :
    submoduleInProof_14 (3000 * (card R + (k + 1) * (w + 1))) fun x => adjoinEqTop (o x = 1 ↔ ¬ ValuationCondition σ lab (κ x)) := by
  have H1 := submoduleGt_88 (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    submoduleGt_94 (σ := σ) (J := ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).supportEqAlgebraMap _) (Comp.CompCondition.existsArithmeticAbelianHeights _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := submoduleGt_70 (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.CompCondition.existsArithmeticAbelianHeights _) (ho.supportEqAlgebraMap _)
  have H := submoduleGt_6 (q := fun x => o x = 1 ↔ ¬ ValuationCondition σ lab (κ x)) (submoduleGt_3 H1 H2)
    (fun x i => adjoinEqTop (σ < logLeFinrank lab (κ x) (toLinearMapToAddMonoidHom i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← cardIdentity_16, valuationConditionIffLab hl, funext_iff, iffAIdentity]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine submoduleInProof_27 H ?_
  have hs := cardBound_171 (lab := lab) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma labGt_3 {Q : Type} [Fintype Q] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, CompCondition (κ · q r)) :
    subalgebraInProof_7 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ j, ∑ q : zMod T × Q, logLeFinrank lab (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, subalgebraInProof_7 (10 ^ 5 * (card (Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i)) + (T + 1) ^ 2))
      fun x : zMod T → ι → F => adjoinEqTop (∑ g, wt (fun p : Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact sumGt_7 (ι := ι) (T := T) (J := Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have submoduleMembership_15 : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine submoduleArg (sumGtProd_2 hb) ?_ fun x => ?_
  · have hs := cardBound_171 (lab := lab) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [prodIdentity]
    refine propextExactsEq ((labIff_3 hl (fun q : zMod T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [cardIdentity_16]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (submoduleMembership_15 fun (q : Q) (r : ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i)) => κ (x g) q r).symm))

def encodeBound_2 (e : submoduleSubmonoidEnd ≃ Fin w) (n : ℕ) (t : submoduleSubmonoidEnd) : F := valuationLeOne w n (e t)
lemma encodeBoundIff (e : submoduleSubmonoidEnd ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : submoduleSubmonoidEnd → F) :
    t = encodeBound_2 e n ↔ normedFieldEqNorm (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [encodeBound_2, Equiv.apply_symm_apply]
    exact kIdentity h
  · intro ht
    funext t'
    simpa [encodeBound_2] using congrFun (aIdentity_2 ht) (e t')
lemma injectiveEncodeBound (e : submoduleSubmonoidEnd ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, encodeBound_2 e a = encodeBound_2 e b → a = b := by
  intro a ha b hb hab
  have h1 := (encodeBoundIff e (lt_of_lt_of_le ha h) (encodeBound_2 e a)).1 rfl
  have h2 := (encodeBoundIff e (lt_of_lt_of_le hb h) (encodeBound_2 e a)).1 hab
  exact h1.symm.trans h2

lemma elimGt_8 [Nonempty ι] [Fintype submoduleSubmonoidEnd] (e : submoduleSubmonoidEnd ≃ Fin w) (hJImpl : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F} {c' : (ι → F) → J' → Bool ⊕ submoduleSubmonoidEnd → F} (hc : ∀ j t, CompCondition (c · j t))
    (hc' : ∀ j t, CompCondition (c' · j t)) :
    submoduleInProof_14 (10 * (card J + card J' + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondInlCondition (encodeBound_2 e) (c x) (c' x)) := by
  have hAevalGt_2 : card submoduleSubmonoidEnd = w := by simpa using Fintype.card_congr e
  have Hc := submoduleGtAddBound (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).supportEqAlgebraMap _) (fun t k => Comp.CompCondition.existsArithmeticAbelianHeights _)
  have Hn : ∀ j : J, submoduleInProof_14 (1 + card submoduleSubmonoidEnd) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      adjoinEqTop (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => submoduleGt_3 (submoduleGt_2 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).supportEqAlgebraMap _)
        (Comp.CompCondition.const 0) (Comp.CompCondition.const 0) fun a _ _ => a = 0)
      (submoduleInProof_40 (submoduleGt_8 (K := submoduleSubmonoidEnd) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).supportEqAlgebraMap _)
        (fun t => Comp.CompCondition.existsArithmeticAbelianHeights _)) fun y => propextExactsEq funext_iff.symm)
  have HsImpl : ∀ j' : J', submoduleInProof_14 (1 + (card submoduleSubmonoidEnd + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      adjoinEqTop (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = valuationLeOne w (equivFinInProof_3 j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          normedFieldEqNorm (valuationLeOne w (equivFinInProof_3 j')) < normedFieldEqNorm (fun i => y (.inr (Fin.last _, i))) ∨
          normedFieldEqNorm (valuationLeOne w (equivFinInProof_3 j')) = normedFieldEqNorm (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => submoduleGt_3 (submoduleGt_2 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).supportEqAlgebraMap _)
        (Comp.CompCondition.const 0) (Comp.CompCondition.const 0) fun a _ _ => a = 1)
      (submoduleGt_3 (submoduleInProof_40 (submoduleGt_8 (K := submoduleSubmonoidEnd) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => valuationLeOne w (equivFinInProof_3 j') (e t)) (fun t => (hc' j' _).supportEqAlgebraMap _) (fun t => Comp.CompCondition.const _))
          fun y => propextExactsEq funext_iff.symm)
        (submoduleSubmoduleGt_5.submoduleGt_7 w (a := fun _ => valuationLeOne w (equivFinInProof_3 j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.CompCondition.const _)
          (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (Comp.CompCondition.const 0) ((hc' j' _).supportEqAlgebraMap _)))
  have H := submoduleGt_13 (G := Fin (card J + 1)) (w := w)
    (v := fun x g => addBound_2 (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) hJImpl)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = valuationLeOne w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = valuationLeOne w (equivFinInProof_3 j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ equivFinInProof_3 j' < n (Fin.last _)))
    Hc (submoduleInProof_40 (submoduleGt_3 (submoduleGt Hn) (submoduleGt HsImpl)) fun y => propextExactsEq ?_)
  · refine submoduleInProof_27 (submoduleInProof_40 H fun x => propextExactsEq ?_) ?_
    · have hrk : ∀ j, finrankLeMinpoly (fun j => c x j (.inl true) = 1) j =
          addBound_2 (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have hcnImpl : addBound_2 (fun j => c x j (.inl true) = 1) (card J) = distBound_5 fun j => c x j (.inl true) = 1 := by
        rw [addBoundIdentity]; unfold distBound_5; convert rfl
      simp only [ElimCondInlCondition, elimCond_4, elimCond_3, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, encodeBound_2, aIdentity_14, Fin.val_castSucc, Fin.val_last, hcnImpl, iffAIdentity, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, hAevalGt_2]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = valuationLeOne w (normedFieldEqNorm fun i => y (.inr (g, i))) i := fun g i => congrFun (aIdentity_2 (a := fun i => y (.inr (g, i))) rfl) i
    have hslImpl : ∀ j' : J', equivFinInProof_3 j' < 2 ^ w := fun j' => lt_of_lt_of_le (equivFinLtCard_2 j') hJ'
    simp only [kIdentity (hslImpl _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {recInl : (P ⊕ W₀ → F) → submoduleInProof_3} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma submoduleGt_21 [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    submoduleInProof_14 (10 * card W₀ + 10 * s) fun x => submoduleInProof_46 recInl (a x) (p x) (y x) := by
  have hl : ∀ i, CompCondition fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact submoduleInProof_40 (submoduleIdentity_8 ha (submoduleGt_8 hy fun _ => Comp.CompCondition.const 0) ((submoduleInProof_14.lift h).comp hl)) fun x => rfl
lemma submoduleGt_32 [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    submoduleInProof_14 (10 * s + 10 * (card P + card W₀)) fun x => submoduleInProof_175 recInl (a x) (p x) (y x) := by
  have hl : ∀ i, CompCondition fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact submoduleInProof_40 (submoduleIdentity_8 ha ((submoduleInProof_14.lift h).comp hl)
    (submoduleGt_3 (submoduleGt_8 hp fun _ => Comp.CompCondition.const 0) (submoduleGt_8 hy fun _ => Comp.CompCondition.const 0))) fun x => rfl

end CompUnusedVariablesTheory_2
end
end ArithmeticProofFramework.DyadicCycleBound
