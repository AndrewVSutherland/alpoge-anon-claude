module
public import P.Framework.DyadicCycleBound.EqualityGadgets.ValCondition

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

namespace mvPowerSeries_6

lemma monoEqSubmodule (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : submoduleInProof_3) * mono i (1, h) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma monoEqSubmodule_2 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : submoduleInProof_3) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma monoEqZero (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma monoIdentity_4 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = adjoinEqTop p * mono i a := by
  by_cases hp : p <;> simp [hp, oneIdentity_2, valueEqZero_9, monoEqZero]

def SubmoduleMonoCondition (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, CompCondition (g · k)) → submoduleInProof_14 1 fun x => mono i (ψ (g x))

structure FinSignTypeAttributeData where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] FinSignTypeAttributeData.fin

lemma existsCardIntermediateField {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → FinSignTypeAttributeData) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.SrcCompatAevalIffTgtData i φ → ∀ m, SubmoduleMonoCondition V i (T m).ψ := by
  obtain ⟨selImpl⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun selImpl fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun selImpl fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine submoduleInProof_40 (submoduleInProof_14.matrixEqAeval (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (selImpl m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact CompCondition.const 0
    | right j => simpa [Fin.append_right] using CompCondition.const (ι := ι) (selImpl m j)
  · have hd : (Function.invFun selImpl fun j => Fin.append (Function.extend (e m) (g x) 0) (selImpl m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun selImpl.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (selImpl m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def evalDistinctEqComapSubmodule {subalgebraInProof_5 E : Type} (f : (subalgebraInProof_5 → F) → E → F) (y : subalgebraInProof_5 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma valueEqZero_251 {subalgebraInProof_5 E : Type} (f : (subalgebraInProof_5 → F) → E → F) (y : subalgebraInProof_5 ⊕ E → F) : (evalDistinctEqComapSubmodule f y).2 = 0 := by
  unfold evalDistinctEqComapSubmodule; split_ifs <;> rfl
lemma monoIdentity_11 {subalgebraInProof_5 E : Type} (i : ℕ) (f : (subalgebraInProof_5 → F) → E → F) (c : subalgebraInProof_5 → F) (a : E → F) :
    mono i (evalDistinctEqComapSubmodule f (Sum.elim c a)) = adjoinEqTop (a = f c) := by
  by_cases h : a = f c <;> simp [evalDistinctEqComapSubmodule, h, oneIdentity_2, valueEqZero_9, monoEqSubmodule_2]

variable [V : Val] {ι subalgebraInProof_5 E Bl J : Type} {s i : ℕ}

lemma submoduleGtElim [Nonempty ι] [Fintype Bl] [Fintype E] {f : (subalgebraInProof_5 → F) → E → F} (hf : SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule f))
    {cd : (ι → F) → Bl → subalgebraInProof_5 → F} (hc : ∀ b k, CompCondition (cd · b k)) {Φ : (ι ⊕ Bl × E → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (card (Bl × E) + (card Bl + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : Bl, submoduleInProof_14 1 fun y : ι ⊕ Bl × E → F =>
      mono i (evalDistinctEqComapSubmodule f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).supportEqAlgebraMap Sum.inl
      · simpa using CompCondition.existsArithmeticAbelianHeights (Sum.inr (b, e) : ι ⊕ Bl × E))
  refine submoduleInProof_14.mono (submoduleCard ((submoduleGtProd hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => adjoinEqTop (u = fun p : Bl × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (sumIdentity_4 (fun p : Bl × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, monoIdentity_11, prodIdentity]
  congr 1
  exact propextExactsEq ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma submoduleGt_17 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (Q : ℕ → Prop) :
    submoduleInProof_14 (4000 * (card J + 1)) fun x => adjoinEqTop (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, CompCondition fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).supportEqAlgebraMap Sum.inl
  have hO : ∀ k : Fin (l + 1), CompCondition fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => CompCondition.existsArithmeticAbelianHeights _
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_15 hA hO) (submoduleCard_3 hO fun z => adjoinEqTop (Q (normedFieldEqNorm z))))
    (fun x => valuationLeOne (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨aIdentity_2 e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [kIdentity hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma submoduleGtOut [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, CompCondition (act · j)) (hvImpl : ∀ j, CompCondition (val · j))
    (ho : ∀ j, CompCondition (out · j)) : submoduleInProof_14 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      adjoinEqTop (∀ o, out x o = submoduleGtAct (act x · = 1) (val x) (ε o)) := by
  refine submoduleInProof_14.mono (actOutMatrix_2 ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => hvImpl j) (fun i _ => ho _)) ?_ fun x => propextExactsEq ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [unfoldExtendIffEq] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [unfoldExtendIffEq] using H (ε.symm i)

omit V in
lemma valueEqZero_265 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : submoduleGtAct (a · = 1) v n = 0 := by
  exact valueEqZero_180 (V₀ := Val.aevalEqZero_2) (by unfold wt at h; convert h)

omit V in
lemma iffValTransLe [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, submoduleGtAct (a · = 1) v (ε o) = submoduleGtAct (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@unfoldExactsEq_2 Val.aevalEqZero_2 _ _ _ _ _ H]⟩
  have hr : finrankLeMinpoly (a · = 1) j < N :=
    lt_of_lt_of_le (cardLtCardEquivFinLt (V₀ := Val.aevalEqZero_2) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [difPosDifNegEq (V₀ := Val.aevalEqZero_2) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
