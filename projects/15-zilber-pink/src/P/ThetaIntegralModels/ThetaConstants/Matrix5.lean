module

public import P.ThetaIntegralModels.ThetaConstants.Congr

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PosDefIsUnitTheory.DependsOnMeasureCondition

open Matrix

theorem oneIdentity_290 {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem valueEqZero_1408 {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem subIdentity_335 {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem matrixMapNegEq_3 {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem mulIdentity_1566 {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def matrixInProof_709 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem matrixMemSymplecticGroup_7 (g : ℕ) (k : ℤ) :
    matrixInProof_709 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixInProof_709, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem matrixArithmeticAction : InfiniteMvPolynomialCondition_4 := by
  intro g k
  refine ⟨matrixInProof_709 g k, matrixMemSymplecticGroup_7 g k, fun τ => ?_⟩
  simp only [arithmeticActionImpl, valuationEqSubring, matrixInProof_709, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, oneIdentity_290, valueEqZero_1408,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def matrixInProof_772 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem matrixMemSymplecticGroup_9 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixInProof_772 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixInProof_772, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem matrixInvEqLeftInv : IsUnitRealZMODConditionCondition := by
  intro g U hU
  refine ⟨matrixInProof_772 U, matrixMemSymplecticGroup_9 U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← mulIdentity_1566, mul_nonsing_inv U hU, oneIdentity_290]
  simp only [arithmeticActionImpl, valuationEqSubring, matrixInProof_772, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, valueEqZero_1408, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def matrixInProof_838 (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem matrixIdentity_1060 (g : ℕ) : (matrixInProof_838 g)ᵀ = matrixInProof_838 g := by
  simp [matrixInProof_838, transpose_single]

theorem matrixIdentity_1065 (g : ℕ) : matrixInProof_838 g * matrixInProof_838 g = matrixInProof_838 g := by
  simp [matrixInProof_838]

def matrixInProof_826 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - matrixInProof_838 g) (-matrixInProof_838 g) (matrixInProof_838 g) (1 - matrixInProof_838 g)

theorem matrixMemSymplecticGroup_8 (g : ℕ) : matrixInProof_826 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := matrixIdentity_1065 g
  rw [matrixInProof_826, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, matrixIdentity_1060]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def matrixInProof_916 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem singleIdentity_109 (g : ℕ) : (matrixInProof_838 g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [matrixInProof_838, single_apply, h]

theorem matrixIdentity_1223 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    valuationEqSubring (matrixInProof_826 g) τ = matrixInProof_916 τ := by
  have h1 : (1 - matrixInProof_838 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [subIdentity_335, oneIdentity_290, singleIdentity_109]
  rw [valuationEqSubring, matrixInProof_826, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, singleIdentity_109, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [matrixInProof_916]
    · simp [matrixInProof_916, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [matrixInProof_916, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem matrixIdentity_1345 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (matrixInProof_916 τ).det = τ 0 0 := by
  have hU : (matrixInProof_916 τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [matrixInProof_916, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [matrixInProof_916, Fin.succ_ne_zero]

theorem singleIdentity_124 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem matrixInProof_816 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    matrixZMod_19 τ * matrixInProof_916 τ =
      (1 - matrixInProof_838 g).map ((↑) : ℤ → ℂ) * τ + (-matrixInProof_838 g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - matrixInProof_838 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [subIdentity_335, oneIdentity_290, singleIdentity_109]
  have h2 : (-matrixInProof_838 g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [matrixMapNegEq_3, singleIdentity_109]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, singleIdentity_124, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matrixZMod_19, matrixInProof_916, Fin.succ_ne_zero]
    field_simp
  · simp [matrixZMod_19, matrixInProof_916, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [matrixZMod_19, matrixInProof_916, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [matrixZMod_19, matrixInProof_916, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem matrixMatrixIdentity_4 : SymplecticGroupMatrixCondition_2 := by
  intro g
  refine ⟨matrixInProof_826 g, matrixMemSymplecticGroup_8 g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [matrixIdentity_1223, matrixIdentity_1345]
  · have hdetImpl : IsUnit (matrixInProof_916 τ).det := by
      rw [matrixIdentity_1345]
      exact Ne.isUnit h
    rw [arithmeticActionImpl, matrixIdentity_1223, matrixInProof_826, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← matrixInProof_816 τ h]
    exact mul_nonsing_inv_cancel_right _ _ hdetImpl

end PosDefIsUnitTheory.DependsOnMeasureCondition
