module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData2
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemIdentity2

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
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem submoduleSystemEqStep (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.SubAntiAntitoneErrData E s W) {N : ℕ} (hN : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : L), (1 : L)) e) (subInProof_20 E s ((N : ℤ) - t) e) =
        (E.ringHomBound (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (EmbeddingIntTheory.stepEqSubmoduleSystem E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have hvImpl := SmulSmulSubTheory.submoduleSystemIdentity_10 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at hvImpl
    rw [← hvImpl, ih (by omega)]
    congr 1
    push_cast
    ring

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
