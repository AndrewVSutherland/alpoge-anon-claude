module

public import P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open ResidueGeometry Finset

variable {n : ℕ}

theorem subMembershipIdentity (a b : Fin n → ℝ≥0) (m : ℕ) : subMembership (fun j => a j + b j) m = subMembership a m + subMembership b m := by
  unfold subMembership; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem mulGt_9 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : subMembership (fun j => t * a j) m = t * subMembership a m := by
  unfold subMembership; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem subMembershipEqSpan {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    subMembership (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, subMembership (a i) m := by
  unfold subMembership; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem subMembershipIdentity_3 (a : Fin n → ℝ≥0) (j : Fin n) : subMembership a j = a j + subMembership a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have hvImpl : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, hvImpl]
  unfold subMembership; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem subMembershipEqZero_2 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : subMembership a m = 0 := by
  unfold subMembership; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def zMod_3 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem zModIdentity_202 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (zMod_3 n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [zMod_3, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [zMod_3]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [zMod_3, this]

theorem subMembershipIdentity_29 {m : ℕ} (hm : m ≤ n) (i : ℕ) : subMembership (zMod_3 n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [subMembership, zMod_3]
  | succ k =>
    rw [subMembership, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [zMod_3]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [zMod_3, this]

theorem evalEqZero_15 {a a' : Fin n → ℝ≥0} (h : SubMembershipCondition a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * zMod_3 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * zMod_3 n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (subMembership a j - subMembership a' j) * zMod_3 n (j + 1) i = subMembership a i - subMembership a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [zMod_3]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [zMod_3, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (subMembership a j - subMembership a' j) * zMod_3 n j i = subMembership a (i + 1) - subMembership a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [zMod_3]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [zMod_3, this]
    · rw [subMembershipEqZero_2 a (by omega), subMembershipEqZero_2 a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [zMod_3, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => subMembership a' j - subMembership a (j + 1), fun j => subMembership a j - subMembership a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (subMembership a' (i : ℕ) - subMembership a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, subMembershipIdentity_3 a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, subMembershipIdentity_3 a' i, add_tsub_cancel_right]

theorem subEqSum {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * zMod_3 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * zMod_3 n j i) (κ : ℝ) : eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((zMod_3 n (j + 1) i : ℝ) - zMod_3 n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := zModIdentity_202 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := zModIdentity_202 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((zMod_3 n (j + 1) i : ℝ) - zMod_3 n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [eNNRealLeMetric, eNNRealLeMetric, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((zMod_3 n (j + 1) i : ℝ) - zMod_3 n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zMod_3 n m q.2.2 else 0
def existsMatrixTrace (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem equivIdentity_9 (l : Λ) (j : Fin n) : (fun q => existsMatrixTrace α γ l j (Equiv.swap α γ q.1, q.2)) = existsMatrixTrace γ α l j := by
  funext ⟨δ, q⟩
  simp only [existsMatrixTrace, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem zModIdentity_87 (hNeInProof : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    existsMatrixTrace α γ l j (α, l', i) = if l' = l then zMod_3 n (j + 1) i else 0 := by
  simp [existsMatrixTrace, gen, hNeInProof]

theorem zModIdentity_74 (hNeInProof : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    existsMatrixTrace α γ l j (γ, l', i) = if l' = l then zMod_3 n j i else 0 := by
  simp [existsMatrixTrace, gen, hNeInProof.symm]

theorem valueEqZero_311 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : existsMatrixTrace α γ l j (δ, l', i) = 0 := by
  simp [existsMatrixTrace, gen, h, h']

def completionIdentity (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (subMembership (fun j => w (α, l, j)) m : ℝ) - subMembership (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem completionIdentityIdentity_2 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (w + w') l m = completionIdentity α γ w l m + completionIdentity α γ w' l m := by
  unfold completionIdentity; simp only [Pi.add_apply, subMembershipIdentity, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem completionIdentityIdentity_6 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (t • w) l m = t * completionIdentity α γ w l m := by
  unfold completionIdentity; simp only [Pi.smul_apply, smul_eq_mul, mulGt_9, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem completionIdentityIdentity_5 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, completionIdentity α γ (w i) l m := by
  unfold completionIdentity; simp only [Finset.sum_apply, subMembershipEqSpan, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem completionIdentityIffSubMembership {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ completionIdentity α γ w l m ↔ subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m := by
  rw [completionIdentity, sub_nonneg, NNReal.coe_le_coe]

theorem completionIdentityIdentity (hNeInProof : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    completionIdentity α γ (existsMatrixTrace α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [completionIdentity, zModIdentity_87 hNeInProof, zModIdentity_74 hNeInProof, ite_true, true_and]
    rw [subMembershipIdentity_29 (m := j + 1) j.2, subMembershipIdentity_29 j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [completionIdentity, zModIdentity_87 hNeInProof, zModIdentity_74 hNeInProof, hl, subMembership]

variable [Fintype σ] {η : ℝ}

def natDegreeIdentity (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η

omit [DecidableEq σ] in
theorem addIdentity_136 (w w' u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η (w + w') u = natDegreeIdentity η w u + natDegreeIdentity η w' u := by
  unfold natDegreeIdentity; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem mulIdentity_244 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η (t • w) u = t * natDegreeIdentity η w u := by
  unfold natDegreeIdentity; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem sumCongrSumCommEq (w u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η w u = natDegreeIdentity η u w := by
  unfold natDegreeIdentity; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem sumIdentity_171 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (∑ i ∈ S, w i) u = ∑ i ∈ S, natDegreeIdentity η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [natDegreeIdentity]
  | cons i S hi ih => rw [sum_cons, sum_cons, addIdentity_136, ih]

theorem genEqMin (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * windowMass η := by
  unfold natDegreeIdentity; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← zModIdentity_202 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * windowMass η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem completionIdentityIdentity_4 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (existsMatrixTrace γ α l j) u = natDegreeIdentity η (existsMatrixTrace α γ l j) u - completionIdentity α γ u l j * windowMass η := by
  have step : ∀ δ, natDegreeIdentity η (gen δ l (j + 1)) u = natDegreeIdentity η (gen δ l j) u + subMembership (fun i => u (δ, l, i)) j * windowMass η := by
    intro δ; rw [genEqMin δ l (m := j + 1) j.2, genEqMin δ l j.2.le, subMembership, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [existsMatrixTrace, existsMatrixTrace, addIdentity_136, addIdentity_136, step, step, completionIdentity]; ring

theorem addIdentity_194 (hNeInProof : α ≠ γ) (l : Λ) (j : Fin n) :
    natDegreeIdentity η (existsMatrixTrace α γ l j) (existsMatrixTrace α γ l j) = (2 * j + 1) * windowMass η := by
  have up := zModIdentity_202 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * windowMass η) (by simp)
  have down := zModIdentity_202 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * windowMass η) (by simp)
  nth_rw 1 [existsMatrixTrace]; rw [addIdentity_136, genEqMin α l (m := j + 1) j.2, genEqMin γ l j.2.le]
  simp only [zModIdentity_87 hNeInProof, zModIdentity_74 hNeInProof, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem expIff (h0 : 0 ≤ windowMass η) (h1 : windowMass η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have fueterPolyaConjectureStatement : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [fueterPolyaConjectureStatement]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have hminImpl : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc natDegreeIdentity η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold natDegreeIdentity; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← fueterPolyaConjectureStatement]; ring

theorem sumBound_73 (l : Λ) (j : Fin n) : ∑ q, (existsMatrixTrace α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := zModIdentity_202 hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [existsMatrixTrace, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem cardBoundIdentity_3 (hNeInProof : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), cardBound η Λ a =
      cardBound η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := evalEqZero_15 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, subEqSum hb hb',
    fun η Λ => ?_⟩
  have logPos : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [cardBound, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [zModIdentity_87 hNeInProof, logPos, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [zModIdentity_74 hNeInProof, logPos, or_true, ite_true, hb', add_mul]
  simp [valueEqZero_311 hα hγ, hα, hγ]

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
