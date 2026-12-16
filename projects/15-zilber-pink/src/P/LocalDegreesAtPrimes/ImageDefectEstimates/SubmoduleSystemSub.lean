import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem submoduleSystemSub_10 : SubDegCondition_2 := by
  intro A S
  rw [SubmoduleSystem.Sub.sIdentity_2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.directSumSubmodules ⊥ ⊥ (SubmoduleSystem.GeneratedBy.bot _) (SubmoduleSystem.GeneratedBy.bot _), SubmoduleSystem.Sub.subEqBot_12]
  have permInProof_11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SubmoduleSystem.GeneratedBy.bot _), SubmoduleSystem.Sub.subEqBot_2]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
