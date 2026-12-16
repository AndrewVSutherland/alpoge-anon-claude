module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
namespace EmbeddingIntTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

def supportMonomialData_4 (E : h.SupportMonomialDataMatrixExtData k) (R : Fin k → ℕ) (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v)) : BinaryForms.Data h.W.M k where
  g := E.g
  det := E.det
  pairwise_point_ne := E.pairwise_point_ne
  z := E.z
  R := R
  int := hR

theorem supportMonomialDataEq_2 (E : h.SupportMonomialDataMatrixExtData k) (R : Fin k → ℕ) (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v))
    (h₀ : E.subalgebraMvPolynomial (0, 1)) : (supportMonomialData_4 E R hR).ringHomBound (0, 1) = E.ringHomBound (0, 1) := by
  have h₀' : (supportMonomialData_4 E R hR).subalgebraMvPolynomial (0, 1) := h₀
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀', ← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀]
  have key := BinaryForms.natAbsIdentity_4 E.toData (supportMonomialData_4 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [supportMonomialData_4]⟩) (fun v => by simp [supportMonomialData_4])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem mulIdentity_448 (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (n * s v)) (e : ℕ) :
    (supportMonomialData_4 E (fun v => n * s v) hR).sections e = subInProof_20 E s n e := by
  simp only [BinaryForms.Data.sections, subInProof_20, subInProof_26, supportMonomialData_4]
  push_cast
  rfl

theorem stepEqSubmoduleSystem (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (n * s v)) (j : ℕ) :
    (E.ringHomBound (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : L), (1 : L)) (j + 1)) (subInProof_20 E s n (j + 1)) := by
  have h₀' : (supportMonomialData_4 E (fun v => n * s v) hR).subalgebraMvPolynomial (0, 1) := h₀
  have key := RedDisjointEmptyLeftTheory.stepEqAdd (supportMonomialData_4 E (fun v => n * s v) hR) h₀' j
  rw [supportMonomialDataEq_2 E _ hR h₀, mulIdentity_448] at key
  have hCardLeR : ((supportMonomialData_4 E (fun v => n * s v) hR).sumR : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [BinaryForms.Data.sumR, supportMonomialData_4, Finset.mul_sum]
  rw [hCardLeR] at key
  exact key

end EmbeddingIntTheory
end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
