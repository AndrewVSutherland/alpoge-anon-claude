module
public import P.ThetaIntegralModels.ThetaConstants.Matrix2
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixInProof_413 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def matrixInProof_446 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def matrixInProof_485 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma matrixIdentity_1086 {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma matrixIdentity_1225 {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem matrixMemSymplecticGroup_3 (k : ℤ) : matrixInProof_413 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixInProof_413, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem matrixIdentity_445 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixInProof_294 (matrixInProof_413 g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [matrixInProof_294, matrixInProof_238, matrixInProof_413, matrixIdentity_1086]

private lemma matrixInvEqLeftInvEq_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem matrixMemSymplecticGroup_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixInProof_446 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixInProof_446, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem matrixInProof_479 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_294 (matrixInProof_446 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [matrixInProof_294, matrixInProof_238, matrixInProof_446, matrixInvEqLeftInvEq_2 hU, Matrix.transpose_map]

theorem matrixMemSymplecticGroup : matrixInProof_485 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixInProof_485, SymplecticGroup.fromBlocks_mem_iff]
  have hE := matrixIdentity_1225 (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma matrixIdentity_964 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixInProof_238 (matrixInProof_485 g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixInProof_238, matrixInProof_485, matrixIdentity_1086, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixInProof_238, matrixInProof_485, matrixIdentity_1086, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma matrixToBlocks_2 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixInProof_485 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixInProof_485 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixInProof_485, matrixIdentity_1086, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixInProof_485, matrixIdentity_1086, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem matrixIdentity_430 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixInProof_238 (matrixInProof_485 g) τ).det = τ 0 0 := by
  rw [matrixIdentity_964, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem matrixIdentity_229 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    matrixInProof_294 (matrixInProof_485 g) τ = matrixInProof_116 τ := by
  have hdetImpl : IsUnit (matrixInProof_238 (matrixInProof_485 g) τ).det := by
    rw [matrixIdentity_430]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : matrixInProof_116 τ * matrixInProof_238 (matrixInProof_485 g) τ =
      (matrixInProof_485 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixInProof_485 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [matrixIdentity_964, matrixToBlocks_2]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [matrixInProof_116, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [matrixInProof_294, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ hdetImpl]

end Arithmetic.AbelianHeights
