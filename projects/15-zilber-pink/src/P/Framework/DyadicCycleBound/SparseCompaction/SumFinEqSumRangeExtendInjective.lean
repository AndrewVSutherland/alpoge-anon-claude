module

public import P.Framework.DyadicCycleBound.SumProductFormulas.AddBound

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma submoduleCard_3 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, CompCondition (g · k))
    (Φ : (K → F) → submoduleInProof_3) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleInProof_697) :
    submoduleInProof_14 (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (submoduleCard_4 K Φ hΦ).comp hg
lemma submoduleGt_8 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, CompCondition (f · k))
    (hg : ∀ k, CompCondition (g · k)) :
    submoduleInProof_14 (card K) fun x => adjoinEqTop (f x = g x) := by
  exact (submoduleGt fun k => submoduleGt_2 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => propextExactsEq funext_iff.symm
lemma succIdentity_6 {n} (c : Fin (n + 1) → F) : normedFieldEqNorm c = (c 0).val + 2 * normedFieldEqNorm fun i => c i.succ := by
  simp only [sumIdentity, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma aIdentity_2 {n k} {a : Fin n → F} (h : normedFieldEqNorm a = k) : a = valuationLeOne n k := by
  subst h; exact injectiveInProof (kIdentity (powStrictBound a)).symm

lemma submoduleGtSum [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (300 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, CompCondition (a · j i)) → (∀ i, CompCondition (o · i)) →
      submoduleInProof_14 (300 * (#S + 1) * (w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j ∈ S, normedFieldEqNorm (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (submoduleGtAdd w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (CompCondition.const _)).mono
      (by simp; omega) fun x => propextExactsEq ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine submoduleInProof_27 (submoduleGt_6 (B := Fin w) (submoduleGt_3 (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).supportEqAlgebraMap _) fun i => CompCondition.existsArithmeticAbelianHeights _)
      (submoduleGtAdd w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).supportEqAlgebraMap _)
        (fun i => CompCondition.existsArithmeticAbelianHeights _) (fun i => (ho i).supportEqAlgebraMap _) (CompCondition.const _)))
      (fun x => valuationLeOne w (∑ j ∈ S, normedFieldEqNorm (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨aIdentity_2 h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, normedFieldEqNorm (a x j) < 2 ^ w := by have := powStrictBound (o x); omega
      rw [kIdentity this]; exact ⟨rfl, h2⟩

def mvPolynomialIdentity_6 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma sumFinEqSumRangeSumSubsetEq {n w} (h : n ≤ w) (a : Fin n → F) : normedFieldEqNorm (mvPolynomialIdentity_6 w a) = normedFieldEqNorm a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : normedFieldEqNorm (mvPolynomialIdentity_6 w a) = ∑ j ∈ range w, g j := by
    rw [sumIdentity, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mvPolynomialIdentity_6, g]; split_ifs <;> simp
  have e2 : normedFieldEqNorm a = ∑ j ∈ range n, g j := by
    rw [sumIdentity, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma constGt [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, CompCondition (a · i)) (i) :
    CompCondition fun x => mvPolynomialIdentity_6 w (a x) i := by
  unfold mvPolynomialIdentity_6; exact CompCondition.diteTrueDiteFalseGt (fun _ => h _) fun _ => CompCondition.const 0

lemma submoduleGt_13 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (hvImpl : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : submoduleInProof_14 s fun x : ι ⊕ G × Fin w → F =>
      adjoinEqTop (∀ g, normedFieldEqNorm (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : submoduleInProof_14 s' fun x : ι ⊕ G × Fin w → F =>
      adjoinEqTop (p (fun i => x (.inl i)) fun g => normedFieldEqNorm fun i => x (.inr (g, i)))) :
    submoduleInProof_14 (card G * w + (s + s')) fun x => adjoinEqTop (p x (v x)) := by
  have hv' : ∀ x g, normedFieldEqNorm (valuationLeOne w (v x g)) = v x g := fun x g => kIdentity (hvImpl x g)
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 h h') (fun x q => valuationLeOne w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (aIdentity_2 (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma submoduleGt_19 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, CompCondition (a · j k)) (ho : ∀ j k, CompCondition (o · j k))
    (hg : ∀ j k, CompCondition (g · j k)) :
    submoduleInProof_14 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => adjoinEqTop (∀ j, o x j = g x (a x j)) := by
  refine (consMvPolynomial ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, CompCondition.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => propextExactsEq ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma submoduleGtAddBound_2 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, CompCondition (act · j)) (hJImpl : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    submoduleInProof_14 (20 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (addBound_2 (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, addBound_2 (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt hJImpl
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGtAddBound (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).supportEqAlgebraMap _) fun t k => CompCondition.existsArithmeticAbelianHeights _)
    (submoduleSubmoduleGt_5.submoduleGt_7 (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => valuationLeOne (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => CompCondition.existsArithmeticAbelianHeights _)
      (fun k => CompCondition.const _) (CompCondition.const _) (CompCondition.const _)))
    (fun x q => valuationLeOne (w + 1) (addBound_2 (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, normedFieldEqNorm (valuationLeOne (w + 1) (addBound_2 (act x · = 1) t)) = addBound_2 (act x · = 1) t :=
      fun t => kIdentity (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (aIdentity_2 (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', kIdentity hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma submoduleGt_10 {ι : Type} {a b c e : (ι → F) → F} (ha : CompCondition a) (hb : CompCondition b) (hc : CompCondition c) (he : CompCondition e)
    (p : F → F → F → F → Prop) : submoduleInProof_14 128 fun x => adjoinEqTop (p (a x) (b x) (c x) (e x)) := by
  exact (submoduleCard_3 (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      adjoinEqTop (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma unfoldExactsEq_2 (h : ∀ j, S j → v j = v' j) : submoduleGtAct S v = submoduleGtAct S v' := by
  funext i; unfold submoduleGtAct; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma unfoldExtendIffEq {K : Type} (v : J → K → F) (i k) : submoduleGtAct S v i k = submoduleGtAct S (v · k) i := by
  unfold submoduleGtAct; split_ifs <;> rfl
lemma pIff {p : Prop} : (adjoinEqTop p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [adjoinEqTop, hp]
end
lemma extendIff {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma extendGt {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    CompCondition fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact CompCondition.diteTrueDiteFalseGt (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.const 0

lemma submoduleGtElim_2 {D : Type} {Φ : (D ⊕ ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (d : D → F) :
    submoduleInProof_14 (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (submoduleCard (B := Unit) ((submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.existsArithmeticAbelianHeights (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => adjoinEqTop (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma powGe (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma submoduleIdentity_8 {Φ Ψ : (ι → F) → submoduleInProof_3} {b : (ι → F) → F} (hb : CompCondition b) (h : submoduleInProof_14 s Φ) (h' : submoduleInProof_14 s' Ψ) :
    submoduleInProof_14 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((actOutMatrix _ _ _ _ hb h).mul (actOutMatrix _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma submoduleInProof_163 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then adjoinEqTop p else adjoinEqTop q : submoduleInProof_3) = adjoinEqTop ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma submoduleSubmoduleCard_2 {A : ℕ} {Φ : (ι → F) → submoduleInProof_3} (h : MvPolynomialInlCarrier A Φ) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleInProof_697) :
    submoduleInProof_14 (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, hCoeffIdentity_17⟩ := h
  refine submoduleInProof_27 (s := 8 * 2 ^ Fintype.card S) (submoduleInProof_40 (submoduleCard_3 (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => CompCondition.existsArithmeticAbelianHeights _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => hCoeffIdentity_17 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma extendIdentity {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → submoduleInProof_3) :
    ∑ y, adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra hNeInProof
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (prodIdentityIndep (left_ne_zero_of_mul hNeInProof) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [oneIdentity_2 hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def logLeNatAbs (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sumEqElim {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact inlEqSum f
lemma aIdentity_3 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end ArithmeticProofFramework.DyadicCycleBound
