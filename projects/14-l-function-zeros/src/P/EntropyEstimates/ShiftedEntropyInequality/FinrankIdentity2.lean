module
public import P.EntropyEstimates.ShiftedEntropyInequality.CoeffGtEqGam
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData

def matrixInProof_864 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v

def finrankIdentity (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (matrixInProof_864 r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem matrixBlockTriangular (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (matrixInProof_864 r v) OrderDual.toDual :=
  fun _ _ hij => matrixIsLt r v (OrderDual.toDual_lt_toDual.1 hij)

theorem isUnitMatrix_14 (r : ℕ) (v : Fin 3) : IsUnit (matrixInProof_864 r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (matrixBlockTriangular r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show matrixInProof_864 r v l l = sd r v l from matrixMatrixTaylor r v l]
  exact (lt_of_lt_of_le (by positivity) (powBoundInProof_210 r v l)).ne'

theorem finrankIdentityEqZero_3 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (existsDenCast : k < l) :
    finrankIdentity r v h k l = 0 := by
  have hLogBound_47 := matrixBlockTriangular r v
  haveI := (matrixInProof_864 r v).invertibleOfIsUnitDet (isUnitMatrix_14 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hLogBound_47
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 existsDenCast))

theorem finrankIdentityEqCastLE (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    finrankIdentity r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have hLogBound_47 := matrixBlockTriangular r v
  haveI := (matrixInProof_864 r v).invertibleOfIsUnitDet (isUnitMatrix_14 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hLogBound_47
  set j := Fin.castLE h l
  have hmul : (matrixInProof_864 r v)⁻¹ * matrixInProof_864 r v = 1 := Matrix.nonsing_inv_mul _ (isUnitMatrix_14 r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : matrixInProof_864 r v j j = sd r v j := matrixMatrixTaylor r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show matrixInProof_864 r v b j = 0 from matrixIsLt r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem finrankIdentityEqMatrix (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (finrankIdentity r v h *ᵥ fun l => toSubmoduleAlg v y (Fin.castLE h l)) k = ((matrixInProof_19 r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have hLogBound_47 := matrixBlockTriangular r v
  haveI := (matrixInProof_864 r v).invertibleOfIsUnitDet (isUnitMatrix_14 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hLogBound_47
  have isCoprimeAlgebraMap_2 : matrixInProof_19 r v * (matrixInProof_19 r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnitMatrix_12 r v)
  have e : matrixInProof_864 r v *ᵥ ((matrixInProof_19 r v)⁻¹ *ᵥ y) = toSubmoduleAlg v y := by
    rw [Matrix.mulVec_mulVec, matrixInProof_864, mul_assoc, isCoprimeAlgebraMap_2, mul_one]
    rfl
  have e2 : (matrixInProof_864 r v)⁻¹ *ᵥ toSubmoduleAlg v y = (matrixInProof_19 r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnitMatrix_14 r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, finrankIdentity]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem matrixMulVecGt {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((toSubmoduleAlg v Z l : ℤ) : ℝ) = toSubmoduleAlg v (fun j => (Z j : ℝ)) l := by
  simp only [toSubmoduleAlg, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : mulEqZero v with _ | t <;> simp [matrixInProof_317, hnd, matrixInProof_429]

end ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData
