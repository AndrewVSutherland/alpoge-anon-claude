module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6
public import P.DiophantineApplications.CurveDerivativeSizes.Coord

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial Finset

theorem matrixMat : CharZeroCardCarrierCondition_5 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := MatrixInProof_4.funcGtCardIdentity Y e
    mat := MatrixInProof_4.matrixInProof_562 Y e
    intermediateFieldAlgebraicNumbers := fun j _ hf => MatrixInProof_4.hhAevalIdentityMem j hf
    hMatIdentity := fun j f => MatrixInProof_4.matrixIdentity_615 e j f
    hKernelMembership := fun p => MatrixInProof_4.kernelMembership e p
    hMatMembership := fun p a b => MatrixInProof_4.matrixMembership_39 e p a b
    hMatEqSub := fun p => MatrixInProof_4.matrixEqSub_3 e p }, fun p a b => ?_⟩
  have hmem := MatrixInProof_4.kernelMembership (Y := Y) e p
  simp only [ModelValuationSubringFieldAdjoinData.matrixInProof_169, hmem, ↓reduceDIte]
  change MatrixInProof_4.matrixInProof_562 Y e (MatrixInProof_4.kernelKernelMembership Y e p) a b = _
  rw [MatrixInProof_4.matrixEqDual, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, MatrixInProof_4.matrixEqAeval_7]
  rw [dualAlgebraMap, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end Corollaries.Curves
