import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.AevalRenameCardEqFintypeCard
set_option autoImplicit false
open IntermediateField FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace GrpLeadingCoeffNeZeroTheory
namespace submoduleInProof_4
variable {σ κ ι : Type} {e g : ℕ}
theorem boundedDegree_75 {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : Bounded e P) : Bounded g P := EffectiveElimination.B.Z.boundedDegree_10 h l
theorem boundedDegreeMembership {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, Bounded e (f a)) : Bounded (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (EffectiveElimination.fromBlocksIdentity σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (boundedDegree_75 le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem valueEqZero_7 [Fintype σ] {Q : MvPolynomial σ AlgebraicNumbersImpl} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem boundedDegreeRename_2 (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : Bounded (e + 1) (rename v (monomial m 1) * X c) :=
  EffectiveElimination.B.Z.boundedDegree_11 (EffectiveElimination.B.Z.boundedDegreeRename_3 ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (EffectiveElimination.B.Z.mvPolynomialBound_3 c)
end submoduleInProof_4
open submoduleInProof_4
end GrpLeadingCoeffNeZeroTheory
