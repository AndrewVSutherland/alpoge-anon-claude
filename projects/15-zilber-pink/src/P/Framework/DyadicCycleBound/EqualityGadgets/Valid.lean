module
public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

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

abbrev dualNumber := Bool ⊕ Unit → F

private def toFunElim_16 : F × F × F ≃ dualNumber where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def encodeBound_2 (b : dualNumber) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : dualNumber) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def ActValidCondition (act : Prop) (b : dualNumber) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sumEqAdd_4 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma sumEqElim_4 {K : Type} [AddCommMonoid K] (f : dualNumber → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (toFunElim_16.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → submoduleInProof_3) (act : Prop)
def matrixInProof_30 (s : addMonoidAlgebra) : submoduleInProof_3 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else adjoinEqTop (s = none)
def submoduleInProof_41 (b : dualNumber) : submoduleInProof_3 := adjoinEqTop (ActValidCondition act b) * if act then ψ (encodeBound_2 b) else 1

variable {ψ act}
lemma actMatrix {D i : ℕ} {p : AddMonoidAlgebraData} {I : Prop}
    (h : ConstVarSaturationData D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    ConstVarSaturationData D i p (act → I) (matrixInProof_30 ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : matrixInProof_30 ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [matrixInProof_30, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : matrixInProof_30 ψ act = fun s => adjoinEqTop (s = none) := by
      funext s; simp [matrixInProof_30, ha]
    rw [e, g]; exact ConstVarSaturationData.sumSmallGt p

lemma matrixEqInl_5 (s : addMonoidAlgebra) :
    matrixInProof_30 ψ act s = ∑ b : dualNumber, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * submoduleInProof_41 ψ act b := by
  rw [sumEqElim_4]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sumEqAdd_4, matrixInProof_30, submoduleInProof_41, ActValidCondition, valid, encodeBound_2, adjoinEqTop, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma submoduleEqZero_6 {b : dualNumber} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : submoduleInProof_41 ψ act b = 0 := by
  have hn : ¬ ActValidCondition act b := by
    rintro ⟨hvImpl, hz⟩
    by_cases ha : act
    · have h' := ((hvImpl ha).1 h0).1
      rw [h1] at h' 
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [submoduleInProof_41, valueEqZero_9 hn]

lemma inlIdentity_33 {b : dualNumber} (h : (encodeBound_2 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold encodeBound_2 at h
  split_ifs at h with h1 h2 <;> simp_all

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
