module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace OneLeIsGaloisTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem imageSubset {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {p : L × L} (hp : E.subalgebraMvPolynomial p) : h.RangeStepCondition (E.ringHomBound p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.sumR)).image
      (fun e => (E.sections e).map (BinaryForms.monomialRow p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [BinaryForms.Data.stepEqComapDistinct E.toData hp]
    by_cases he : E.sectionCoeffCountAt a ≤ 2 * E.sumR
    · exact Or.inl ⟨E.sectionCoeffCountAt a, he, rfl⟩
    · exact Or.inr (BinaryForms.Data.topIdentity_12 E.toData hp (by omega))
  · rw [BinaryForms.Data.stepEqComapDistinct E.toData hp]
    exact SubmoduleSystem.GeneratedBy.map _ (BinaryForms.Data.submoduleSystem_2 E.toData (fun v b => (E.fin v).2 b) 0 (E.sectionCoeffCountAt a)).2

end OneLeIsGaloisTheory
end ZeroFreeHalfPlane.Field
