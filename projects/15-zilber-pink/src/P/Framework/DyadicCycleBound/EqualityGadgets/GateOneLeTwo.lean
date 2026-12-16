module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def GateCondition (D j s : ℕ) (f : (ι → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  submoduleBinaryPolynomial s f ∧ ∀ a, CoeffSupportCondition j (j + 1) (f a) ∧ idealEqLog D (f a) ≤ 2 ^ (2 * s)

def ElimCondition_6 (g : (ι → submoduleInProof_6 l) → submoduleInProof_6 l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma ElimCondition_6.existsArithmeticAbelianHeights (i : ι) : ElimCondition_6 fun x : ι → submoduleInProof_6 l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma ElimCondition_6.opt (o : Option κ) (r : κ → ι) : ElimCondition_6 fun x : ι → submoduleInProof_6 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma prodLeCard_11 {D s : ℕ} {J : Type} [Fintype J] {f : J → submoduleInProof_3} (h : ∀ c, idealEqLog D (f c) ≤ 2 ^ (2 * s)) :
    idealEqLog D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (prodBound _ _).trans <| (prod_le_prod₀ (fun c _ => valueNonneg _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma sumLePow_9 {D k m : ℕ} {B : Type} [Fintype B] {f : B → submoduleInProof_3} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ m) : idealEqLog D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (sumBound_2 _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma submoduleGtSum_5 {J : Type} [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ c, submoduleInProof_14 s (Φ c)) :
    submoduleInProof_14 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, submoduleInProof_14 (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => actOutMatrix _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (submoduleGt_5 (h c) Sum.inl)
  have hb := submoduleGt_5 (submoduleCard_4 J fun b => adjoinEqTop (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine submoduleInProof_40 (submoduleCard (hb.mul (submoduleGtProd hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [valueEqZero_9 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [oneIdentity_2 ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace GateCondition
variable {f g : (ι → submoduleInProof_6 l) → submoduleInProof_3}

lemma mono (h : GateCondition D j s f) (hs : s ≤ s') : GateCondition D j s' f :=
  ⟨submoduleInProof_27 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : GateCondition D j s f) (e : ∀ a, g a = f a) : GateCondition D j s g :=
  ⟨submoduleInProof_40 h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : GateCondition D j s f) {t : (κ → submoduleInProof_6 l) → ι → submoduleInProof_6 l} (ht : ∀ i, ElimCondition_6 (t · i)) :
    GateCondition D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y matrixInProof => t (fun k p => y (k, p)) matrixInProof.1 matrixInProof.2) fun matrixInProof => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht matrixInProof.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, matrixInProof.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, matrixInProof.2), id, fun y => by simp [hr]⟩

lemma inlMemInr {J : Type} [Fintype J] {f : J → (ι → submoduleInProof_6 l) → submoduleInProof_3} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J * s) fun x => ∏ c, f c x :=
  ⟨submoduleGtProd fun c => (h c).1, fun a => ⟨CoeffSupportCondition.inlMemInr fun c _ => ((h c).2 a).1, prodLeCard_11 fun c => ((h c).2 a).2⟩⟩

lemma mprInProof {B : Type} [Fintype B] {f : (ι ⊕ B → submoduleInProof_6 l) → submoduleInProof_3} (h : GateCondition D j s f) :
    GateCondition D j (card B * 2 ^ l + s) fun x => ∑ b : B → submoduleInProof_6 l, f (Sum.elim x b) := by
  have hc : card (B × zMod l) = card B * 2 ^ l := by simp
  have hr := submoduleGt_5 h.1 fun matrixInProof : (ι ⊕ B) × zMod l =>
    (matrixInProof.1.elim (fun i => .inl (i, matrixInProof.2)) fun b => .inr (b, matrixInProof.2) : ι × zMod l ⊕ B × zMod l)
  refine ⟨submoduleInProof_40 (hc ▸ submoduleCard hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨CoeffSupportCondition.mprInProof fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (sumLePow_9 (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → submoduleInProof_6 l) → submoduleInProof_3} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨submoduleGtSum_5 fun c => (h c).1, fun a => ⟨CoeffSupportCondition.mprInProof fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with hJImpl | hJImpl
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (sumLePow_9 Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    GateCondition D j (card J * 2 ^ l) fun x : ι → submoduleInProof_6 l => adjoinEqTop (∀ c, x (a c) = x (b c)) := by
  refine ⟨submoduleInProof_14.mono (submoduleGt fun c => submoduleGt fun p : zMod l => submoduleGt_2 (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => propextExactsEq (by simp [funext_iff]), fun x => ⟨SignTypeExactsCondition.epImpl (by submoduleInProof_697), (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩⟩

end GateCondition

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
