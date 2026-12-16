import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCondition_11
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem linearMapIdentity_2 (A : SubmoduleMaskElimMaskData) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F s) ⊥ := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

end PrimesMatrixCondition_11

open PrimesMatrixCondition_11 in
theorem grpOverSubmoduleSystem (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_11 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (grpOver A ℓ t S).2.2.2
  have hK : A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleSystem.Sub.comap s ⊥ ⊓ (A.B.grpOver ℓ S).map t =
      (A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥).map t := by
    rw [← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.relGrpOver ℓ (s * t) S = A.B.relGrpOver ℓ s (S.map (intMatrixCast A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.grpOver ℓ (S.map (intMatrixCast A.F t))).map s) (((A.B.grpOver ℓ S).map t).map s) := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver, mulIdentity_45, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity]
    exact (A.B.pl ℓ).T.rel_add (SubmoduleSystem.Sub.monoIdentity s hXY) (grpOver A ℓ s (S.map (intMatrixCast A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.relIdentity_8 s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.relGrpOver ℓ t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleSystem.Sub.comap s ⊥)
        ((A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥).map t) := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver, linearMapIdentity_2, (grpOver A ℓ s (S.map (intMatrixCast A.F t))).2.2.1, (grpOver A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
