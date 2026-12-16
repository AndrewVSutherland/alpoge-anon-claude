module

public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace LatticeIndexCardCarrierCoordinate
variable {D X Λ C submoduleInProof_23 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option submoduleInProof_23)) (op : X → C → (Λ → W) → submoduleInProof_3)

def equivPerm_11 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma equivPermEqO (k : D) (b : Bool) (o : X) : equivPerm_11 π k b (valuationLtOne_3 π k b o) = o := by
  cases b <;> simp [equivPerm_11, valuationLtOne_3]
lemma equivPermEqV (k : D) (b : Bool) (v : X) : valuationLtOne_3 π k b (equivPerm_11 π k b v) = v := by
  cases b <;> simp [equivPerm_11, valuationLtOne_3]

def submoduleInProof_250 (submoduleInProof_23 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (submoduleInProof_23 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, equivPerm_11 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def submoduleInProof_278 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → submoduleInProof_3 :=
  if i.2.2 < t then fun w => adjoinEqTop (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def submoduleInProof_242 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (submoduleInProof_23 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => submoduleInProof_250 π submoduleInProof_23 v i (m i.1 (equivPerm_11 π i.1 i.2.1 v))
def submoduleInProof_274 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → submoduleInProof_3 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => submoduleInProof_278 cl W i (m i.1 (equivPerm_11 π i.1 i.2.1 v))

lemma inrIff_4 (v i) (t : D × X × Fin z) (b : Bool) : submoduleInProof_242 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valuationLtOne_3 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [submoduleInProof_242, submoduleInProof_250]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [equivPermEqV, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [equivPermEqO, h]

lemma submoduleIff_44 (t : D × X × Fin z) :
    (∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, inrIff_4, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma submoduleNeInr (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleInProof_242 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, inrIff_4, h]

lemma submoduleEqInl {o : submoduleInProof_23} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleInProof_242 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [submoduleInProof_242, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [submoduleInProof_242, submoduleInProof_250] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma equivPermLeSum :
    ∑ v, subgroupEquivEval (fun i : D × Bool × Fin z => i.2.2 < m i.1 (equivPerm_11 π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [sumIdentity_30]
  simp only [depIdentity_3, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (equivPerm_11 π k true) (m k),
    Equiv.sum_comp (equivPerm_11 π k false) (m k), two_mul]

private lemma cardFiniteDimensional {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (equivPerm_11 π i.1 i.2.1 v)) :
    subgroupEquivEval p ≤ ∑ v, subgroupEquivEval (q v) + 2 * ∑ k, ∑ o, m k o :=
  (sumIdentity_30 p).trans_le ((sum_le_sum fun v _ => (inlIdentity_13 _).trans_le
    (add_le_add (candLe (h1 v)) (candLe (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (equivPermLeSum π m) _))

lemma finsuppLeCard : subgroupEquivEval (fun p : X × _ => submoduleInProof_242 (z := z) π m st p.1 p.2 ≠ none) +
    subgroupEquivEval (fun p : X × _ => submoduleInProof_274 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (subgroupEquivEval (st v · ≠ none) + subgroupEquivEval (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (cardFiniteDimensional π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (cardFiniteDimensional π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [submoduleInProof_242, submoduleInProof_274, submoduleInProof_250, submoduleInProof_278, funext_iff])

lemma submoduleGt_26 :
    subgroupEquivEval (fun p : X × _ => ∃ t, submoduleInProof_242 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (cardFiniteDimensional π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [submoduleInProof_242, submoduleInProof_250])

variable [Fintype W] [Zero W]
lemma iteratedPreimage (x : submoduleInProof_23 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleInProof_242 π m st v i) (w i)) *
      ∏ c, submoduleInProof_274 π cl m op v c w =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (w i)) * (∏ c, op v c w) *
        adjoinEqTop (∀ k b (j : Fin z), j < m k (equivPerm_11 π k b v) → w (cl k b j) = y (k, equivPerm_11 π k b v, j)) := by
  simp only [inlEqSum]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleInProof_242 π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (equivPerm_11 π n.1 n.2.1 v) then y (n.1, equivPerm_11 π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, IsSaturatedImpl x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, submoduleInProof_242, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [submoduleInProof_250]
      split_ifs <;> simp [IsSaturatedImpl]
    · rcases st v i with _ | _ | o <;> simp [IsSaturatedImpl]
  simp only [hS, ← mulIdentity_11, mul_assoc, sumIdentity_4, Fintype.prod_sum_type]
  simp only [submoduleInProof_274, Sum.elim_inl, Sum.elim_inr, submoduleInProof_278, ite_apply, Pi.one_apply, ← prodIdentity,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma equivPermSubmodule (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (adjoinEqTop ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (equivPerm_11 π k b v) → a v (cl k b j) = y (k, equivPerm_11 π k b v, j)) : submoduleInProof_3) =
      adjoinEqTop (∀ k o (j : Fin z), j < m k o →
        a (valuationLtOne_3 π k false o) (cl k false j) = a (valuationLtOne_3 π k true o) (cl k true j)) := by
  refine sumIdentity_19 (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (valuationLtOne_3 π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, equivPermEqO, equivPermEqO] <;> rwa [equivPermEqO]
  · cases b <;> simp only [if_pos hj, equivPermEqV, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, equivPermEqO]
      rwa [equivPermEqO]
    · exact h0 _ hj

lemma valueImpl (x : submoduleInProof_23 → W) :
    ∑ a : X → Λ → W, (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      adjoinEqTop (∀ k o (j : Fin z), j < m k o →
        a (valuationLtOne_3 π k false o) (cl k false j) = a (valuationLtOne_3 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      adjoinEqTop (∀ t, (∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleInProof_242 π m st v i) (w i)) *
        ∏ c, submoduleInProof_274 π cl m op v c w := by
  simp only [iteratedPreimage, submoduleIff_44, ← sumIdentity_8, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, prodIdentity]
  rw [← equivPermSubmodule π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mulIdentity_11]
  ring

end LatticeIndexCardCarrierCoordinate

lemma sumLeB_4 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma idealMvPowerSeries.powLePowIffRightOneLtTwo {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : idealMvPowerSeries m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    DecCardCondition e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    submoduleInProof_27 (V₀ := Val.aevalEqZero_2) c h2⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
