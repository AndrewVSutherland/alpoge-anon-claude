module

public import P.Framework.DyadicCycleBound.MatchingTransfer.ActInrCondition
public import P.Framework.DyadicCycleBound.MatchingTransfer.ToRingHomEqFinrank
import P.Framework.DyadicCycleBound.MatchingTransfer.MaskCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] (A : matrixAddSubgroup x w)

def AddSubgroupElimCondition (D i : ℕ) (p : AddMonoidAlgebraData) : Prop := ∀ (y : Bool → addSubgroupInProof x w → F) t,
  ConstVarSaturationData D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, adjoinEqTop (InlCondition_2 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev maximalIdealMembership (b : Bool) : matrixInProof_45 x w ⊕ submoduleInProof_7 x w := .inl (.inl (.inl (.inl b)))
def hcoordEach (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (y : J → addSubgroupInProof x w → F) (t : J → Bool × addSubgroupInProof x w → F)
    (v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) : submoduleInProof_3 :=
  adjoinEqTop (rangeRenaming c) * (adjoinEqTop (∀ j, v j = v (fderivIdentityInl c j)) *
    ∏ j, existsMatrixTrace A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sumEqElim_2 {R : Type} {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) (k : Bool → ℕ) :
    ∑ st : addMonoidAlgebra, adjoinEqTop ((fun c => if st = some c then 1 else 0) = k) * adjoinEqTop (InlCondition_2 a st) =
      (adjoinEqTop ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : submoduleInProof_3) := by
  obtain ⟨s, hs⟩ := HeightTransferImpl.existsTwoInl (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, InlCondition_2 a st ↔ st = s := hs
  simp only [hs', mul_comm _ (adjoinEqTop (_ = s)), sumIdentity_4, (hs' s).2 rfl _, pIff]

lemma elimIdentity_23 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (y y' : addSubgroupInProof x w → F)
    (t t' : Bool × addSubgroupInProof x w → F) :
    FilterExpCondition_2 D i p 1 0 (fun _ : Unit => adjoinEqTop (y = y') * submoduleInProof_94 t * submoduleInProof_94 t')
      (fun _ (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          submoduleInProof_94 t'))
      fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  refine (addGtMul_2 (m' := 0) (FilterExpCondition_2.ackMembership fun _ => h2 (fun b => cond b y' y) t) (fun _ => submoduleInProof_94 t')
    (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ => (oneBound_3 _).trans (by simp)).congr
    (fun _ => by simp only [← mulIdentity_11, cond_false, cond_true, submoduleInProof_94]; ring) fun _ k => ?_
  conv_lhs => rw [sumEqElim, sumEqElim, sumEqElim]
  simp only [maximalIdealMembership, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset addMonoidAlgebra))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : hvImpl a ≤ 1
  · erw [← sumEqElim_2 ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma inlIdentity_78 (t : Bool × addSubgroupInProof x w → F) : FilterExpCondition_2 D i p 1 0 (fun _ : Unit => submoduleInProof_94 t)
    (fun _ (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) =>
      adjoinEqTop ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * submoduleInProof_94 t)
    fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  have z (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := matrixInProof_45 x w) (β := submoduleInProof_7 x w)]
  refine ((FilterExpCondition_2.const (f := fun _ : Unit => submoduleInProof_94 t) (m := 0) (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl)
    fun _ => (oneBound_3 _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [propextExactsEq (z _), mul_left_comm _ (adjoinEqTop (_ = (0 : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F))), sumIdentity_4]
  simp [maximalIdealMembership]

lemma submoduleIdentity_46 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)
    (y : J → addSubgroupInProof x w → F) (t : J → Bool × addSubgroupInProof x w → F) :
    FilterExpCondition_2 D i p (card J) 0
      (fun _ : Unit => adjoinEqTop (rangeRenaming c ∧ ∀ i j, InlInrCondition c i j → ∀ k, y i k = y j k) * ∏ j, submoduleInProof_94 (t j))
      (fun _ => hcoordEach A c y t) fun _ v b => wt fun j => v j (maximalIdealMembership b) * c j (.inl false) := by
  by_cases hV : rangeRenaming c
  swap
  · exact constAevalIff (fun _ => by simp [hV]) fun _ _ => by simp [hcoordEach, hV]
  have hπ := fderivIdentity_4 c hV
  have pair (j : {j // InlCondition c j}) : FilterExpCondition_2 D i p 1 0
      (fun _ : Unit => if fderivIdentityInl c j = j then submoduleInProof_94 (t j) else
        adjoinEqTop (y j = y (fderivIdentityInl c j)) * submoduleInProof_94 (t j) * submoduleInProof_94 (t (fderivIdentityInl c j)))
      (fun _ (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) =>
        existsMatrixTrace A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if fderivIdentityInl c j = j then 1 else existsMatrixTrace A (c (fderivIdentityInl c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (fderivIdentityInl c j)) (t (fderivIdentityInl c j)))
      fun _ v b => if v (maximalIdealMembership b) = 1 then 1 else 0 := by
    by_cases n : fderivIdentityInl c j = j
    · exact (inlIdentity_78 (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [existsMatrixTrace, n, inlNeOne hπ n]
    · obtain ⟨a1, a2, a3, a4Impl⟩ := inlIdentity_16 hπ n j.2
      exact (elimIdentity_23 h0 h1 h2 (y j) (y (fderivIdentityInl c j)) (t j) (t (fderivIdentityInl c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [existsMatrixTrace, n, a1, a2, a3, a4Impl]
  refine sumCongrExacts (n := fun _ v b => ∑ j : {j // InlCondition c j}, if v j (maximalIdealMembership b) = 1 then 1 else 0)
    (((FilterExpCondition_2.inlMemInr pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [propextExactsEq (and_iff_right hV), propextExactsEq (iffInl hπ y), ← prodIdentity, ← prod_mul_distrib,
      prod_pair (inlConditionIff hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : fderivIdentityInl c j = j
    · simp [n, inlNeOne hπ n]
    · obtain ⟨a1, -, a3, -⟩ := inlIdentity_16 hπ n j.2
      have e k : y (fderivIdentityInl c j) k = y j k ↔ y j k = y (fderivIdentityInl c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, mulIdentity_11, and_self, mul_assoc]
  · simp only [hcoordEach, oneIdentity_2 hV, one_mul]
    exact prodIdentity_24 (inlConditionIff hπ) (fun (u : _ → _ → F) =>
        adjoinEqTop ((fun b => ∑ j, if u j (maximalIdealMembership b) = 1 then 1 else 0) = k))
      fun j v => existsMatrixTrace A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold hcoordEach at hF
    rw [sumIdentity_41, ← sum_subtype (univ.filter (InlCondition c)) (by simp)
      fun j => if v j (maximalIdealMembership b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (valueEqZero_7 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases aIdentity_3 (v j (maximalIdealMembership b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases aIdentity_3 (c j (.inl false)) with r | r <;> simp [e, r, InlCondition, act]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
