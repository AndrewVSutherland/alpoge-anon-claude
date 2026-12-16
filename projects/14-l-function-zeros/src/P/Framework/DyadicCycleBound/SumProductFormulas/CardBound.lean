module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ActUse
import P.Framework.DyadicCycleBound.SortingByKeys.Submodule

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

private lemma expLeIco {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma cardBound_169 (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM hvImpl c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine expLeIco _ _ (fun _ => hM _) fun i j hij => hvImpl _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma submoduleInProof_4.submoduleBound_20 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (grpOverEqSpan : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      normedFieldEqNorm (fun b => x (σ x p, grpOverEqSpan b)) ≤ normedFieldEqNorm fun b => x (σ x q, grpOverEqSpan b)) ∧
    submoduleInProof_4 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := existsSubmodule_2 (τ := τ) grpOverEqSpan (n := n) (by omega)
  have hN : submoduleInProof_14 _ (submoduleInProof_134 (n := n + 1) grpOverEqSpan) := submoduleInProof_40 (submoduleCard (hL.mul ((submoduleInProof_126 (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (submoduleGt_5 hN rr).mono ?_ fun x => propextExactsEq ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma submoduleInProof_4.cardBound_30 {A C I unpairPair submoduleInProof_25 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype unpairPair]
    [Fintype submoduleInProof_25] {N q τ : ℕ} (equivPerm : A × C ≃ I) (ac : submoduleInProof_25 ↪ unpairPair) (h1 : card I * card unpairPair ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × unpairPair → F) → Equiv.Perm I, (∀ (x : I × unpairPair → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (equivPerm (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card submoduleInProof_25) ∧
      submoduleInProof_4 (N * q ^ 20) fun x (p : I × unpairPair) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × unpairPair)
  · refine ⟨fun _ => 1, fun x c => ?_, submoduleInProof_40 oneGt fun _ => oneIdentity_2 (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty submoduleInProof_25 := ⟨fun s => hE.false (equivPerm (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, tendstoGtAtTop⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty unpairPair := ⟨tendstoGtAtTop⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := unpairPair)
  have toBlocksInProof_2 : card submoduleInProof_25 ≤ card unpairPair := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card unpairPair) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × unpairPair → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have hvImpl : ∀ b : submoduleInProof_25 → F, ∑ s, normedFieldEqNorm (mvPolynomialIdentity_6 τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [sumFinEqSumRangeSumSubsetEq hτ, sumIdentity, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × unpairPair → F) → I × (unpairPair ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => valuationLeOne τ (wt fun s => x (p.1, ac s)) t
  have hg1 : submoduleInProof_4 (card I * (card unpairPair + 300 * (card submoduleInProof_25 + 1) * (τ + 1))) g1 :=
    (submoduleGt fun p : I => submoduleGt_3 (submoduleGt_8 (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
      (submoduleGtSum (J := submoduleInProof_25) (w := τ) (a := fun y s => mvPolynomialIdentity_6 τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => constGt (fun _ => CompCondition.existsArithmeticAbelianHeights _) t)
        fun _ => CompCondition.existsArithmeticAbelianHeights _)).mono le_rfl fun y => propextExactsEq <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (aIdentity_2 (h.trans (hvImpl _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = valuationLeOne τ (wt fun s => y (.inl (p, ac s))) from
          funext h, kIdentity (hw (fun i => y (.inl i)) p), hvImpl]⟩
  obtain ⟨f, finj, hf⟩ := cardBound_169 A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (equivPerm.symm i)) (finj.comp equivPerm.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := submoduleInProof_4.submoduleBound_20 (I := I) (Kv := unpairPair ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (submoduleInProof_4.submoduleCard_2 fun k =>
    submoduleInProof_4.submoduleGt_11 (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (equivPerm p), ac s)) (card submoduleInProof_25)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (equivPerm p) (equivPerm q) (by
          show f (equivPerm.symm (equivPerm p)) < f (equivPerm.symm (equivPerm q)); simpa using hpq)
        change normedFieldEqNorm (valuationLeOne τ (wt fun s => x (σ' (g1 x) (equivPerm p), ac s))) ≤
          normedFieldEqNorm (valuationLeOne τ (wt fun s => x (σ' (g1 x) (equivPerm q), ac s))) at this
        rwa [kIdentity (hw _ _), kIdentity (hw _ _)] at this) c
    rw [← (equivPerm.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have hq1Impl : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have hValuationEqBy := Nat.mul_le_mul_right τ hR
    have e1 : card unpairPair + τ ≤ card unpairPair * (τ + 1) := by nlinarith
    have e2 : card unpairPair + 300 * (card submoduleInProof_25 + 1) * (τ + 1) ≤ card unpairPair * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card submoduleInProof_25 + 1 ≤ 2 * card unpairPair by omega)]
    have e3Impl : card unpairPair + τ + 3 * τ + τ + 4 ≤ card unpairPair * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left hq1Impl 3)
    have aevalEqEvalEval : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) e3Impl), Nat.mul_le_mul h1 aevalEqEvalEval,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end ArithmeticProofFramework.DyadicCycleBound
