module

public import P.Framework.DyadicCycleBound.SparseCompaction.Deduction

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
variable {ι κ J submoduleSubmonoidEnd Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
  {s s' : ℕ}
def mvPolynomialPolynomial_3 (u f : F) : submoduleInProof_3 := if u = 1 then adjoinEqTop (f = 1) else if f = 1 then -1 else 1
private lemma unfoldIfNeg (u f : F) : SignTypeExactsCondition (mvPolynomialPolynomial_3 u f) := by unfold mvPolynomialPolynomial_3; submoduleInProof_697
private lemma oneIdentity_442 : mvPolynomialPolynomial_3 0 0 = 1 := by
  unfold mvPolynomialPolynomial_3; rw [if_neg (by decide), if_neg (by decide)]
private lemma colIdentity_9 (a : F) : mvPolynomialPolynomial_3 0 (a + 1) = -mvPolynomialPolynomial_3 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases aIdentity_3 a with rfl | rfl <;> simp [mvPolynomialPolynomial_3, z, o]
lemma addEqZero_11 {α : Type} {P : α → Prop} {f : α → α} {W : α → submoduleInProof_3} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * adjoinEqTop (P a) + W (f a) * adjoinEqTop (P (f a)) = 0 := by
  by_cases p : P a
  · rw [oneIdentity_2 p, oneIdentity_2 (h a p), w a p]; ring
  · rw [valueEqZero_9 p, valueEqZero_9 fun q => p (e a ▸ h _ q)]; ring
lemma valuationStrictBound_10 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → submoduleInProof_3} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * adjoinEqTop (p b) = adjoinEqTop q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma elimIdentity_21 {k : ℕ} (hJImpl : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → submoduleInProof_3)
    (r : J × ((Unit ⊕ submoduleSubmonoidEnd) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    submoduleInProof_14 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ ∀ x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F,
      PrImpl x = ∑ a, L (Sum.elim x a) * DeductionImpl fun i => Sum.elim x a (r i) := by
  have hcvImpl : ∀ j, normedFieldEqNorm (valuationLeOne k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => kIdentity ((Fin.is_lt _).trans_le hJImpl)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (valuationLeOne k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, hcvImpl] using congrArg (fun g => normedFieldEqNorm (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, mvPolynomialPolynomial_3 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    adjoinEqTop (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ prodEvalIdentity : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ prodEvalIdentity.1 = true) → y (.inr (j, .inr prodEvalIdentity)) = e j prodEvalIdentity.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr prodEvalIdentity)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (SignTypeExactsCondition.inlMemInr fun _ => unfoldIfNeg _ _).mul (SignTypeExactsCondition.adjoinEqTop _), fun x => ?_⟩
  · refine (submoduleInProof_14.mul (submoduleGtProd fun j => submoduleInProof_14.val (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inr (true, 0))))
      (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inr (false, 0)))) (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inr (false, 0))))
      (fun u v _ => mvPolynomialPolynomial_3 0 (u + v)) fun _ _ _ => unfoldIfNeg _ _) (submoduleGt fun j => submoduleGt_3
      (submoduleGt fun v => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inl v))) (CompCondition.existsArithmeticAbelianHeights (.inl (j, .inl (.inl true))))
        (CompCondition.existsArithmeticAbelianHeights (.inl (j, .inr v))) fun m a b => m = a * b)
      (submoduleGt fun prodEvalIdentity => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inl (j, .inl (.inl true))))
        (CompCondition.existsArithmeticAbelianHeights (.inl (j, .inl (.inl false)))) (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inr prodEvalIdentity)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ prodEvalIdentity.1 = true) → m = e j prodEvalIdentity.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := InlInrCondition fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → submoduleInProof_3 := fun b =>
    ∏ j, mvPolynomialPolynomial_3 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ prodEvalIdentity : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ prodEvalIdentity.1) → b (j, .inr prodEvalIdentity) = e j prodEvalIdentity.2) ∧
        (a j ≠ 1 → b (j, .inr prodEvalIdentity) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ submoduleSubmonoidEnd, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * adjoinEqTop (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (mulIdentity_11 _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ submoduleSubmonoidEnd, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have matrixInProof_8 : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have statement_eq_proof_type : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), matrixInProof_8 b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [PrImpl]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun prodEvalIdentity =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ prodEvalIdentity.1)
          then e w.1 prodEvalIdentity.2 else e (μ w.1) prodEvalIdentity.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine valuationStrictBound_10 a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, oneIdentity_442]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => statement_eq_proof_type b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [matrixInProof_8 b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (statement_eq_proof_type b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := matrixInProof_8 b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have prodEqMul : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, prodEqMul, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, hvImpl, hvalImpl⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, generalPositionGt⟩ := hvImpl i m.1
        rcases generalPositionGt (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact generalPositionGt l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, eqnCutSubIff⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases aIdentity_3 (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [hvalImpl i j ⟨ha.trans h, h, eqnCutSubIff⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, eqnCutSubIff⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have hTuple_2 : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (valueEqZero_9 ?_).trans ?_
    · rintro ⟨hvImpl, -⟩; obtain ⟨j, m, r, -⟩ := hvImpl i hi; exact r (hno j m)
    obtain ⟨δ, hInlIdentity_5, hSupportHouseEqBy⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun prodEvalIdentity => if M i w.1 ∧
        ¬(o i = 1 ↔ prodEvalIdentity.1) ∧ prodEvalIdentity.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (statement_eq_proof_type b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, hInlIdentity_5, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, hSupportHouseEqBy, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, hSupportHouseEqBy, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, eqnCutSubIff⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (eqnCutSubIff t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (eqnCutSubIff t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, hInlIdentity_5, hInlIdentity_5, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, hSupportHouseEqBy, hSupportHouseEqBy, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [hSupportHouseEqBy, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [hSupportHouseEqBy, hSupportHouseEqBy]; rcases aIdentity_3 (o i) with h | h <;> simp [h, hTuple_2, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, colIdentity_9]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have ddImpl : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, ddImpl, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => addEqZero_11 (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, hSupportHouseEqBy, if_pos] at this
    · simp at this
    · exact ⟨hTuple_2, by simp, rfl⟩
lemma submoduleCard_8 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    submoduleInProof_14 (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + 1) ^ 2)
      (DeductionImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) :=
  submoduleInProof_40 (consMvPolynomial _ J submoduleSubmonoidEnd Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun x => by simp only [DeductionImpl, funext_iff]
variable {N k τ v b : ℕ}
lemma submoduleInProof_126 (hJImpl : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card submoduleSubmonoidEnd + card Kv + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1002 * (N * b * (k + 1) ^ 2)) (PrImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := elimIdentity_21 (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) (hJImpl.trans hN)
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleCard (hL.mul (submoduleGt_5 (submoduleCard_8 (submoduleSubmonoidEnd := Unit ⊕ submoduleSubmonoidEnd)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (hJImpl.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul hJImpl hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def submoduleInProof_134 {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (z : Bool × Fin n × Kv → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) p, i))
private lemma lexStrictBound {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma rangeRenamingIff {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = valuationLeOne τ q) (v : Bool × Fin N → V → F) :
    (rangeRenaming (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, InlInrCondition (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = valuationLeOne τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have hvImpl : ∀ q q' : Fin N, valuationLeOne τ q = valuationLeOne τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← kIdentity (q.2.trans_le hN), e, kIdentity (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [rangeRenaming, InlInrCondition, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = valuationLeOne τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, hvImpl]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, hvImpl] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma existsSubmodule_5 {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → submoduleInProof_3)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, CompCondition (r · i)) ∧
    submoduleInProof_14 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧
    ∀ z, submoduleInProof_134 (n := n + 1) grpOverEqSpan z = ∑ a, L (Sum.elim z a) * PrImpl (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => adjoinEqTop (∀ p : Fin n, normedFieldEqNorm (fun b => y (.inl (true, p.castSucc, grpOverEqSpan b))) * 2 ^ τ +
      normedFieldEqNorm (fun t => y (.inr (p.castSucc, t))) <
      normedFieldEqNorm (fun b => y (.inl (true, p.succ, grpOverEqSpan b))) * 2 ^ τ + normedFieldEqNorm (fun t => y (.inr (p.succ, t)))),
    fun y evalInProof => Sum.elim (Sum.elim (fun b => cond b 1 (cond evalInProof.1.1 1 0))
      fun t => cond evalInProof.1.1 (y (.inr (evalInProof.1.2, t))) (valuationLeOne τ evalInProof.1.2 t))
      (fun i => y (.inl (evalInProof.1.1, evalInProof.1.2, i))) evalInProof.2,
    ?_, submoduleInProof_27 (submoduleGt fun p => submoduleInProof_14.xLeExp_2 (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
      (fun _ => CompCondition.existsArithmeticAbelianHeights _)) (by simp), fun _ => SignTypeExactsCondition.adjoinEqTop _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact CompCondition.const _ | exact CompCondition.existsArithmeticAbelianHeights _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have hvImpl : ∀ q : Fin (n + 1), normedFieldEqNorm (valuationLeOne τ q) = q := fun q => kIdentity (hq q)
  simp only [submoduleInProof_134, PrImpl, mulIdentity_11, Sum.elim_inl, Sum.elim_inr]
  symm
  refine submoduleSubmoduleGt_5.sumEqCountP
    (fun pt => valuationLeOne τ (Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) pt.1) pt.2)
    fun a => ?_
  rw [rangeRenamingIff hn (fun j t => cond j.1 (a (j.2, t)) (valuationLeOne τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (normedFieldEqNorm fun b => z (true, p, grpOverEqSpan b)) = normedFieldEqNorm fun b => z (false, σ p, grpOverEqSpan b) :=
      fun p => congrArg normedFieldEqNorm (funext fun b => congrFun (hσ p).2 (grpOverEqSpan b))
    have ht : ∀ p, (normedFieldEqNorm fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = valuationLeOne τ (σ p) from (hσ p).1, hvImpl]
    obtain rfl : σ = Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, lexStrictBound (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (normedFieldEqNorm fun b => z (true, p, grpOverEqSpan b)) =
        normedFieldEqNorm fun b => z (false, Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) p, grpOverEqSpan b) :=
      fun p => congrArg normedFieldEqNorm (funext fun b => hs p (grpOverEqSpan b))
    dsimp only
    rw [hk, hk, hvImpl, hvImpl, lexStrictBound (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b))).1 rfl
      Fin.castSucc_lt_succ)
lemma existsSubmodule_2 {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → submoduleInProof_3)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, CompCondition (r · i)) ∧ submoduleInProof_14 (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, submoduleInProof_134 (n := n + 1) grpOverEqSpan z = ∑ a, L (Sum.elim z a) * PrImpl (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := existsSubmodule_5 grpOverEqSpan hn; exact ⟨L, r, h1, h2, h3⟩

end
end ArithmeticProofFramework.DyadicCycleBound
