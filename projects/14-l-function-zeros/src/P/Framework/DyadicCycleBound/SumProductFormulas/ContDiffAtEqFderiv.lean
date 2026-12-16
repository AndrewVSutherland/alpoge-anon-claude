module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ArgTag
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Step

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def submatrixEqMul (u : Fin n ⊕ K → F) : ℕ := normedFieldEqNorm fun i => u (.inl i)
def mulIdentity_5 (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ submatrixEqMul u < submatrixEqMul v then u else v
def contDiffAtEqFderiv (u : Fin n ⊕ K → F) := toLex (submatrixEqMul u, Fintype.equivFin _ u)
lemma iffOfLexMulIdentity {u v : Fin n ⊕ K → F} : contDiffAtEqFderiv u = contDiffAtEqFderiv v ↔ u = v := by
  simp +contextual [contDiffAtEqFderiv]

private lemma ofLexIdentity_19 (u : Fin n ⊕ K → F) : (ofLex (contDiffAtEqFderiv u)).1 = submatrixEqMul u := rfl

private lemma appendIff {T σ : ℕ} (c : zMod (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma mulIdentityIdentity_4 {u} (l : zMod u × Fin u) (it : zMod u → Fin n ⊕ K → F)
    (h : ∀ p, submatrixEqMul (it p) = submatrixEqMul (it (p + l.1)) → it p = it (p + l.1)) :
    minMax_3 l (fun p => contDiffAtEqFderiv (it p)) = fun p => contDiffAtEqFderiv (mulIdentity_5 (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [minMax_3, mulIdentity_5]
  rcases lt_trichotomy (submatrixEqMul (it p)) (submatrixEqMul (it (p + l.1))) with e | e | e
  · have : contDiffAtEqFderiv (it p) ≤ contDiffAtEqFderiv (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : contDiffAtEqFderiv (it (p + l.1)) ≤ contDiffAtEqFderiv (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma iffAIdentity {a : F} {p : Prop} : a = adjoinEqTop p ↔ (a = 1 ↔ p) := by
  unfold adjoinEqTop; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma mulIdentityIdentity_3 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : CompCondition b) (hu : ∀ k, CompCondition (u · k))
    (hvImpl : ∀ k, CompCondition (v · k)) (ho : ∀ k, CompCondition (o · k)) : submoduleInProof_14 (13 * (n + card K + 1)) fun x =>
      adjoinEqTop ((submatrixEqMul (u x) = submatrixEqMul (v x) → u x = v x) ∧ o x = mulIdentity_5 (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, CompCondition (f · k)) → ∀ k,
      CompCondition fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).supportEqAlgebraMap _
  have W (j : Fin 4) : CompCondition fun y : ι ⊕ Fin 4 → F => y (.inr j) := CompCondition.existsArithmeticAbelianHeights _
  have c (i : Fin 4) (t : F) :=
    submoduleSubmoduleGt_5.submoduleGt_7 n (fun k => L hu (.inl k)) (fun k => L hvImpl (.inl k)) ((W 0).map fun _ => t) (W i)
  have h01Impl : (0 : F) ≠ 1 := by decide
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (submoduleGt_3 (submoduleGt_3
    (c 0 0) (c 1 1))
    (submoduleGt_2 (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (submoduleGt_2 (W 3) (hb.supportEqAlgebraMap Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (submoduleGt fun k => submoduleGt_3 (submoduleGt_3 (submoduleGt_2 (W 2) (L hu k) (L hvImpl k) fun r s t => r = 1 → s = t)
      (submoduleGt_2 (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (submoduleGt_2 (W 3) (L ho k) (L hvImpl k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![adjoinEqTop (submatrixEqMul (u x) < submatrixEqMul (v x)), adjoinEqTop (submatrixEqMul (u x) ≤ submatrixEqMul (v x)), adjoinEqTop (submatrixEqMul (u x) = submatrixEqMul (v x)),
      adjoinEqTop (b x = 0 ↔ submatrixEqMul (u x) < submatrixEqMul (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [adjoinEqTop, submatrixEqMul, h01Impl]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ submatrixEqMul (u x) < submatrixEqMul (v x)) <;> simp [adjoinEqTop, h01Impl, mulIdentity_5, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [iffAIdentity, submatrixEqMul] <;> grind

lemma submoduleEqOfLex {T σ : ℕ} (ly : List (zMod (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → zMod σ → Fin n ⊕ K → F), (∀ q k, CompCondition (it · q k)) → ∃ Θ : (zMod T → ι → F) → submoduleInProof_3,
    subalgebraInProof_7 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = adjoinEqTop (ValuationSubringEquivPermToLexData (fun a => (ofLex a).1) ly fun p =>
        contDiffAtEqFderiv (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (zMod (T + σ) × Fin (T + σ))) (f : zMod (T + σ) → Fin n ⊕ K → F) :
        ValuationSubringEquivPermToLexData (fun a => (ofLex a).1) ly fun p => contDiffAtEqFderiv (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l leCiSupBddAboveRangeLe ih => exact ⟨fun p _ => congrArg contDiffAtEqFderiv (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [minMax_3, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, submoduleArgProdGt.loc oneGt, fun x _ => by simp [hP, oneIdentity_2]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, submoduleArgProdGt.loc oneGt, fun x _ => by simp [ValuationSubringEquivPermToLexData, oneIdentity_2]⟩
  | cons l leCiSupBddAboveRangeLe ih =>
    intro ι ad it hitImpl
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ zMod σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => CompCondition.existsArithmeticAbelianHeights _
    obtain ⟨l1, l2Impl⟩ := l
    have : Nonempty (zMod T × (ι ⊕ zMod σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : zMod σ) : CompCondition fun y : zMod T × (ι ⊕ zMod σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q l2Impl := by
      induction l2Impl using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [CompCondition.existsArithmeticAbelianHeights _, CompCondition.const _]
    set a : zMod T := fun i => l1 (i.castAdd σ)
    set a' : zMod σ := fun i => l1 (i.natAdd T)
    refine ⟨_, submoduleArgProdGt.mono (elimGt_2 (matrixIdentity_25 (prodGt_3 (submoduleGtProd fun q => mulIdentityIdentity_3 (hb q)
      (fun k => (hitImpl q k).supportEqAlgebraMap fun i => (0, .inl i))
      (fun k => (hitImpl (q + a') k).supportEqAlgebraMap fun i => (a, .inl i))
      fun k => CompCondition.existsArithmeticAbelianHeights (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (zMod σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← submoduleEqMul, ← submoduleEqProd]
    refine submoduleSubmoduleGt_5.sumEqCountP (fun g r => mulIdentity_5 (Fin.append g r.1 l2Impl = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : zMod T) (q : zMod σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [ValuationSubringEquivPermToLexData, ofLexIdentity_19, iffOfLexMulIdentity, appendIff, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, mulIdentityIdentity_4 (l1, l2Impl)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem tagIsEmptyOrNonempty : TagCardCondition_2 := by
  intro ι J submoduleSubmonoidEnd Kv _ _ _ σ T ad tag val hJImpl ht hvImpl
  rcases isEmpty_or_nonempty J with hJ0Impl | hJ0Impl
  · exact ⟨_, submoduleArgProdGt.loc oneGt, fun x _ => by simp [oneIdentity_2]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := zMod τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : zMod τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hLogBound_51, hs⟩ := submoduleInProof_134.existsSConditionSubmodule (T + τ)
  obtain ⟨Θ, hΘ, hEqInProof_53⟩ := submoduleEqOfLex (n := card submoduleSubmonoidEnd) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin submoduleSubmonoidEnd).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, hvImpl _ _]
  refine ⟨Θ, submoduleArgProdGt.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      hLogBound_51.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow hJImpl; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card submoduleSubmonoidEnd + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card submoduleSubmonoidEnd + card Kv + 1))]
  rw [hEqInProof_53 x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine propextExactsEq ?_
  simp only [ofLexIdentity_19, iffOfLexMulIdentity, submatrixEqMul, Sum.elim_inl, injectiveInProof.eq_iff, appendIff,
    (Fintype.equivFin submoduleSubmonoidEnd).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem tagNofun : TagCardCondition := by
  intro ι J submoduleSubmonoidEnd Kv _ _ _ σ tag val hJImpl ht hvImpl
  obtain ⟨Θ, hΘ, e⟩ := tagIsEmptyOrNonempty ι J submoduleSubmonoidEnd Kv σ 0 Fin.elim0 tag val hJImpl ht hvImpl
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGt_5 (submoduleInProof_246 hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end ArithmeticProofFramework.DyadicCycleBound
