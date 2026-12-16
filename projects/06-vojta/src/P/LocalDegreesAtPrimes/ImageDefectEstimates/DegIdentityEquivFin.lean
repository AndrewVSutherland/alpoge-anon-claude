import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DegSubCondition

variable (A : SubmoduleMaskElimMaskData)

private theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMatrix A.F e * reindexMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMatrix, Ne.symm hk])
    (by simp)]
  simp [reindexMatrix, Matrix.one_apply, eq_comm]

theorem degIdentity_10 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleSystem.Sub.subEqBot_2 (reindexMatrix A.F e), A.dg.reindex e ⊥ (SubmoduleSystem.GeneratedBy.bot ι)]

theorem degIdentity_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleSystem.Sub.subEqTop_5 (mulEqOne_17 A e), A.dg.reindex e ⊤ (SubmoduleSystem.GeneratedBy.top ι)]

theorem degIdentity_12 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SubmoduleSystem.Sub.subEqBot_12, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.bot ι) (SubmoduleSystem.GeneratedBy.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degEqZero
  rw [unit, add_zero]

theorem degIdentity_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleSystem.Sub.subEqTop_11, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.top ι) (SubmoduleSystem.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero_2
  rw [unit, add_zero]

theorem degIdentity_15 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degIdentity_12, degIdentity_10 A (Equiv.emptySum (Fin 0) Unit), ← degIdentity_5,
      degIdentity_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degEqZero, A.degEqZero_2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degIdentity_10 A e, degIdentity_12, ← degIdentity_9 A e, degIdentity_5]
    exact ih

end DegSubCondition

theorem degIdentityEquivFin : DegSubCondition := fun A ι _ => by
  rw [DegSubCondition.degIdentity_10 A (Fintype.equivFin ι), DegSubCondition.degIdentity_9 A (Fintype.equivFin ι)]
  exact DegSubCondition.degIdentity_15 A _

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
