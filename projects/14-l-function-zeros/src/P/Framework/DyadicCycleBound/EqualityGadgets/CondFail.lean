module
public import P.Framework.DyadicCycleBound.SumProductFormulas.AccTerm
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev dualNumber := Fin 3 ⊕ Bool
abbrev fail {matrixInProof_2 : Type} : dualNumber ⊕ matrixInProof_2 := .inl (.inr true)

variable {J z κ : ℕ} {Bl matrixInProof_2 : Type} [Fintype Bl] [Fintype matrixInProof_2]

def maximalIdealMembership (st : BsImpl J z) (f : dualNumber) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encardLeB (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (st : BsImpl J z) : dualNumber ⊕ matrixInProof_2 → F := Sum.elim (fun f => adjoinEqTop (maximalIdealMembership st f)) (nm st)

lemma encardBound (nm : BsImpl J z ↪ (matrixInProof_2 → F)) : (encardLeB nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma inlIff_3 (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (st : BsImpl J z) (f : dualNumber) : encardLeB nm st (.inl f) = 1 ↔ maximalIdealMembership st f := @pIff Val.aevalEqZero_2 _

def distBound_5 (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (f : dualNumber) : ℕ := #{b | c b (.inl f) = 1}
def elimCond_5 (κ m : ℕ) (s : addMonoidAlgebra) (f : dualNumber) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def elimCond_2 (κ m : ℕ) (s : addMonoidAlgebra) (f : dualNumber) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def ElimCondCardCondition (κ : ℕ) (s : addMonoidAlgebra) (c : Bl → dualNumber ⊕ matrixInProof_2 → F) : Prop :=
  ∀ f, elimCond_5 κ (card Bl) s f ≤ distBound_5 c f ∧ distBound_5 c f ≤ elimCond_2 κ (card Bl) s f

lemma ElimCondCardCondition.failLeMul {c : Bl → dualNumber ⊕ matrixInProof_2 → F} (h : ElimCondCardCondition κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma distBoundLeCard (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (f : dualNumber) : distBound_5 c f ≤ card Bl := card_le_univ _

lemma iffDistBoundInl (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) :
    ElimCondCardCondition κ s (fun b => encardLeB nm (st b)) ↔ CharZeroCondition_4 κ s st := by
  have hc (f : dualNumber) : distBound_5 (fun b => encardLeB nm (st b)) f = #{b | maximalIdealMembership (st b) f} := by simp only [distBound_5, inlIff_3]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card Bl ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card Bl := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card Bl := card_le_univ _
  have hd (c : Fin 3) : mulEqZero st c ≤ card Bl := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → mulEqZero st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ mulEqZero st 0 + mulEqZero st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [mulEqZero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | maximalIdealMembership (st b) (.inl c)} = mulEqZero st c := by
    unfold mulEqZero; congr 1; ext; simp [maximalIdealMembership]
  have e1 : #{b | maximalIdealMembership (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [maximalIdealMembership]
  have e2 : #{b | maximalIdealMembership (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [maximalIdealMembership]
  rcases s with _ | _ | _ <;>
    simp only [ElimCondCardCondition, CharZeroCondition_4, elimCond_5, elimCond_2, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma matrixInProof_349 (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (s : addMonoidAlgebra) (T : Bl → (dualNumber ⊕ matrixInProof_2 → F) → submoduleInProof_3)
    (hT : ∀ b c, (¬ ∃ st, encardLeB nm st = c) → T b c = 0) :
    ∑ c : Bl → dualNumber ⊕ matrixInProof_2 → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, T b (c b) =
      ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, T b (encardLeB nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => encardLeB nm (st b))
    (fun _ _ h => funext fun b => encardBound nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [iffDistBoundInl]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, encardLeB nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma submoduleGtAct_5 {w : ℕ} {act : (ι → F) → Bl → F} (ha : ∀ j, CompCondition (act · j)) (hw : card Bl < 2 ^ (w + 1))
    (lo hi : ℕ) : submoduleInProof_14 (40 * (card Bl + 1) * (w + 1)) fun x =>
      adjoinEqTop (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card Bl
  · have hn (j : Bl) : CompCondition fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := submoduleGtAddBound_2 hn hw (n := card Bl - lo) (by omega)
    have h2 := submoduleGtAddBound_2 ha hw (n := min hi (card Bl)) (by omega)
    refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_3 h1 h2) (le_of_eq (by ring))) fun x => propextExactsEq ?_
    have k1Impl : addBound_2 (fun b => act x b = 1) (card Bl) = #{b | act x b = 1} := by
      rw [addBoundIdentity]; congr
    have k2Impl : addBound_2 (fun b => act x b + 1 = 1) (card Bl) = #{b | ¬ act x b = 1} := by
      rw [addBoundIdentity]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases aIdentity_3 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : CompCondition fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_2 hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => propextExactsEq ?_
    have : #{b | act x b = 1} ≤ card Bl := card_le_univ _
    simp only [iff_false]
    omega

lemma submoduleGt_43 {w : ℕ} {c : (ι → F) → Bl → dualNumber ⊕ matrixInProof_2 → F} (hc : ∀ j k, CompCondition (c · j k)) (hw : card Bl < 2 ^ (w + 1))
    (s : addMonoidAlgebra) : submoduleInProof_14 (200 * (card Bl + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondCardCondition κ s (c x)) :=
  submoduleInProof_27 (submoduleGt fun f => submoduleGtAct_5 (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (elimCond_5 κ (card Bl) s f) (elimCond_2 κ (card Bl) s f))
    (le_of_eq (by simp only [dualNumber, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma submoduleGtMono {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ → ∀ t, submoduleInProof_14 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let selImpl : T → T → F := fun t t' => adjoinEqTop (t' = t)
  have hs : selImpl.Injective := fun t t' h => by
    have := congrFun h t
    simp only [selImpl, oneIdentity_2 rfl] at this
    exact (@pIff Val.aevalEqZero_2 _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun selImpl (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, evalIdentity, hvImpl, hφ⟩ t => ?_⟩
  have hh : V.SrcCompatAevalIffTgtData j ψ' := ⟨tb, e.trans evalIdentity, hvImpl, hφ⟩
  have hg (k : T ⊕ A) : CompCondition fun u : A → F => Sum.elim (selImpl t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => selImpl t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine submoduleInProof_40 (submoduleInProof_14.matrixEqAeval hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
