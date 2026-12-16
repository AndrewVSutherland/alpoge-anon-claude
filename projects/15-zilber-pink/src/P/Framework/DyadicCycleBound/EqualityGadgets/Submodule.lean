module

public import P.Framework.DyadicCycleBound.EqualityGadgets.Valid

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2
variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma elimRowBound (row s) : elimRow row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [elimRow]

def RowSubmoduleCondition (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < elimRow row (st t.1)
def submoduleRow {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def mulIdentity_50 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → submoduleInProof_3) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : submoduleInProof_3 :=
  adjoinEqTop ok * ∏ j : Fin z, if j < c then ψ (st j) (submoduleRow cl j x) else 1
def submoduleInProof_262 (A : IsCompactIsOpenCondition 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : submoduleInProof_3 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (elimRowBound ..)))))
  else 1
def CondLenCondition (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def CondSideRowCondition {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (condSide row s true) (.inr (false, p)) = w (condSide row s false) (.inl (cl (condSide row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma rowEqElimRow : subgroupEquivEval (RowSubmoduleCondition row c st) = ∑ j : Fin z, if j < c then elimRow row (st j) else 0 := by
  rw [sumIdentity_30]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [RowSubmoduleCondition, h, depIdentity_3, Fin.card_filter_val_lt, elimRowBound]
lemma sumEqMul_4 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma rowLeMul (hc : c ≤ z) : subgroupEquivEval (RowSubmoduleCondition row c st) ≤ 8 * c := by
  rw [rowEqElimRow, ← sumEqMul_4 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [elimRowBound .., le_rfl]
lemma addEqIsRight (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ subgroupEquivEval (RowSubmoduleCondition true c st) + J = 8 * c ∧
    subgroupEquivEval (RowSubmoduleCondition false c st) = 3 * c + 5 * J + 5 * subgroupEquivEval fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨subgroupEquivEval fun j : Fin z => j < c ∧ st j = .inl true,
    (candLe fun j h => h.1).trans (by rw [depIdentity_3, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [rowEqElimRow] <;> simp only [sumIdentity_17, mul_sum, ← sumEqMul_4 hc 8, ← sumEqMul_4 hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, elimRow]

variable (row c st) in
abbrev ValuationSubringEquivPermToLexData := Σ j : {j : Fin z // j < c}, Fin (elimRow row (st j))
def evalEqUniv (t : ValuationSubringEquivPermToLexData row c st) : Fin z := .ofNat z (finrankLeMinpoly (RowSubmoduleCondition row c st) (t.1, t.2.castLE (elimRowBound ..)))
lemma rowIdentity_6 (hc : 8 * c ≤ z) (t : ValuationSubringEquivPermToLexData row c st) :
    evalEqUniv t = finrankLeMinpoly (RowSubmoduleCondition row c st) (t.1, t.2.castLE (elimRowBound ..)) ∧ evalEqUniv t < subgroupEquivEval (RowSubmoduleCondition row c st) := by
  have h : finrankLeMinpoly (RowSubmoduleCondition row c st) (t.1, t.2.castLE (elimRowBound ..)) < subgroupEquivEval (RowSubmoduleCondition row c st) :=
    cardLtCardEquivFinLt ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((rowLeMul (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma rowInjective (hc : 8 * c ≤ z) : (evalEqUniv : ValuationSubringEquivPermToLexData row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (iEqJ (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((rowIdentity_6 hc _).1.symm.trans ((congrArg Fin.val e).trans (rowIdentity_6 hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma rowIff (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : ValuationSubringEquivPermToLexData row c st, evalEqUniv t = p) ↔ p < subgroupEquivEval (RowSubmoduleCondition row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (rowIdentity_6 hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := nIdentity_5 h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((rowIdentity_6 hc _).1.trans e)⟩

def inlMemCone (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend evalEqUniv θ 0 u.2)
      (if u.2 < c * 4 then x (condSide row (v = 2) false) (cl (condSide row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma rowInjective_2 (hc : 8 * c ≤ z) : (inlMemCone cl x : (ValuationSubringEquivPermToLexData row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [inlMemCone, (rowInjective hc).extend_apply] using congrFun (congrFun e 0) (true, evalEqUniv t)
lemma valueEqZero_536 (hc : 8 * c ≤ z) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (v u)
    (h : ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u) :
    inlMemCone cl x θ v u = 0 := by
  unfold inlMemCone
  by_cases hvImpl : v = 0 ∨ v = 2
  · rw [if_pos hvImpl]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨hvImpl, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨hvImpl, (rowIff hc p).1 hp⟩
  · exact if_neg hvImpl
lemma rowGtElim (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) :
    CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (inlMemCone cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [inlMemCone, condSide, hp], fun p _ => by simp [inlMemCone]⟩
lemma expIdentityGtMatrix (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrixLePow_4 : ∀ v u, ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u → y v u = 0)
    (mulGeSt : CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W, inlMemCone cl x θ = y := by
  refine ⟨fun t => y 0 (true, evalEqUniv t), funext fun v => funext fun u => ?_⟩
  by_cases hl : CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [inlMemCone, condSide, hp] using (mulGeSt.1 false p hp).symm
      · simpa [inlMemCone, condSide, hp] using (mulGeSt.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < subgroupEquivEval (RowSubmoduleCondition row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (rowIff hc p).2 hp
      · simp [inlMemCone, (rowInjective hc).extend_apply]
      · simpa [inlMemCone, (rowInjective hc).extend_apply] using mulGeSt.2 _ hp
  · rw [valueEqZero_536 hc _ v u hl, matrixLePow_4 v u hl]

variable {A : IsCompactIsOpenCondition 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → submoduleInProof_3}
lemma submoduleEqSide (hc : 8 * c ≤ z) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, submoduleInProof_262 A row c cl v j (st j) (fun i => finrankLeMinpoly (RowSubmoduleCondition row c st) (j, i))
      (Sum.elim (x v) (inlMemCone cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => submoduleRow cl j x (condSide row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [submoduleInProof_262, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, inlMemCone, submoduleRow, condSide, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (rowInjective hc).extend_apply θ 0 ⟨j, i⟩

def submoduleInProof_256 (A : IsCompactIsOpenCondition 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → submoduleInProof_3 :=
  j.elim (fun _ => adjoinEqTop ok) fun j => submoduleInProof_262 A row c cl v j (st j) fun i => finrankLeMinpoly (RowSubmoduleCondition row c st) (j, i)

lemma submoduleIdentity_111 (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : mulIdentity_50 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, adjoinEqTop (∀ u, ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u → y v u = 0) *
        ∏ j, submoduleInProof_256 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      adjoinEqTop (CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hok : ok
  · rw [mulIdentity_50, ArithmeticProofFramework.DyadicCycleBound.oneIdentity_2 hok, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← prodEqSum_2]
    refine Fintype.sum_of_injective (inlMemCone cl x) (rowInjective_2 hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra hNeInProof
      exact hy (expIdentityGtMatrix hc (fun v => ArithmeticProofFramework.DyadicCycleBound.prodIdentityIndep (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeInProof) v (mem_univ v))))
        (ArithmeticProofFramework.DyadicCycleBound.prodIdentityIndep (right_ne_zero_of_mul hNeInProof)))
    · simp only [ArithmeticProofFramework.DyadicCycleBound.oneIdentity_2 (rowGtElim θ), ArithmeticProofFramework.DyadicCycleBound.oneIdentity_2 (valueEqZero_536 hc θ _),
        mul_one, one_mul, submoduleInProof_256, Fintype.prod_option,
        Option.elim_none, Option.elim_some, ArithmeticProofFramework.DyadicCycleBound.oneIdentity_2 hok]
      simp only [← submoduleEqSide hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [mulIdentity_50, submoduleInProof_256, Fintype.prod_option, ArithmeticProofFramework.DyadicCycleBound.valueEqZero_9 hok]

lemma mulIdentityRow (hA : ∀ s side, 𝓦.RelativeInequalityAt _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    RelativeInequalityAtFinrankCondition (U := Bool × Fin z) (52 * c + 4) (mulIdentity_50 ψ c cl st ok) (CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl)
      (CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st))) (submoduleInProof_256 A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => submoduleIdentity_111 h hc ok⟩
  · rcases j with _ | j
    · by_cases hok : ok
      exacts [𝓦.coeffEqSupport _ (.inr (ArithmeticProofFramework.DyadicCycleBound.oneIdentity_2 hok)), 𝓦.coeffEqSupport _ (.inl (ArithmeticProofFramework.DyadicCycleBound.valueEqZero_9 hok))]
    · unfold submoduleInProof_256 submoduleInProof_262
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact ZeroRelativeInequalityAtSubmodule.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.coeffEqSupport 1 (.inr rfl)
  · have h1 : subgroupEquivEval (CondLenCondition (z := z) c (subgroupEquivEval (RowSubmoduleCondition row c st)) v) ≤ 12 * c := by
      rw [sumIdentity_30, Fintype.sum_bool]
      refine (add_le_add (candLe fun p h => h.2) (candLe fun p h => h.2)).trans ?_
      have := rowLeMul (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, depIdentity_3, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : subgroupEquivEval (fun j => submoduleInProof_256 A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [sumIdentity_17, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (sumEqMul_4 (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma submoduleEqMulIdentity (κ : Fin z → dualNumber) : ∏ j : Fin z, submoduleInProof_41 (fun s => ψ s (submoduleRow cl j x)) (j < c) (κ j) =
    mulIdentity_50 ψ c cl (fun j => encodeBound_2 (κ j)) (∀ j : Fin z, ActValidCondition (j < c) (κ j)) x := by
  simp only [submoduleInProof_41, mulIdentity_50, prod_mul_distrib, prodIdentity]

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
