module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GenEqAlgebraMap
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.IffEquivIdentity
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.UniqueProdBlockDiagonalApplyTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry Matrix

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem supportMonomialEqSum_4 {U : ι → A.M.Sub Unit} (hU : ∀ i, A.IsStepGenerated (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.rationalMapDegreeDefect (BinaryForms.piSubspace U) (Matrix.diagonal w) = ∑ i, FiniteMassSubmoduleSystem.rank (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [ArithmeticGaussianGeometry.FinSubfieldOverData.equivIdentity_4, hdiag, d.submatrixIdentity_6 e e (ArithmeticGaussianGeometry.submoduleSystemSub_3 hU) (Matrix.blockDiagonal t),
    FromColsSubTheory.submoduleSystemEqSum_3 d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.addIdentity_31 (hU j) 1 (hw j), d.matrixEqZero_11 (hU j), SubmoduleSystem.Sub.matrixEqS, zero_add]

end ArtinLSeries.NodeInterpolation.UniqueProdBlockDiagonalApplyTheory
