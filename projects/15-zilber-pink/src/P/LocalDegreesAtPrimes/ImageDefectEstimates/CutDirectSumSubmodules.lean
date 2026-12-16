import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubMatrixCondition_2

theorem arithmeticActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction W (intMatrixCast R (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

theorem arithmeticActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : arithmeticAction W (intMatrixCast R (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arithmeticActionEqSum, intMatrixCast, inclRightMatrix]

theorem submoduleSystemIdentity_41 (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (projLeftMatrix ι κ)) (⊥ : A.M.Sub ι) =
      SubmoduleSystem.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (intMatrixCast A.F (inclRightMatrix ι κ))) := by
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqBot_3,
    Submodule.mem_bot, arithmeticActionEqInl_2, arithmeticActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end SubMatrixCondition_2

open SubMatrixCondition_2 in
theorem cutDirectSumSubmodules : ∀ (_ : DegSubCondition), SubMatrixCondition_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerImpl := A.dg.directSumSubmodules (⊥ : A.M.Sub ι) (X.comap (intMatrixCast A.F (inclRightMatrix ι κ))) (SubmoduleSystem.GeneratedBy.bot ι) (SubmoduleSystem.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerImpl
  rw [addLeCard, submoduleSystemIdentity_41, hkerImpl]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
