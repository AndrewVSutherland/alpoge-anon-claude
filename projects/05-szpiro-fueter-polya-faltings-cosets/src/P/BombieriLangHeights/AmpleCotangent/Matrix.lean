module
public import P.BombieriLangHeights.AmpleCotangent.NumberFieldMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open Function Matrix

namespace MatrixMvPolynomialCondition_2

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def matrixInProof_534 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem matrixEqMatrixCons (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (matrixInProof_534 z y I).det = matrixCons_2 z y I :=
  rfl

omit [Field F] in
theorem matrixIdentity_915 [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (matrixInProof_534 z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      matrixInProof_534 z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [matrixInProof_534]
  · simp [matrixInProof_534, h]

theorem matrixConsIdentity_2 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((matrixInProof_534 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      matrixCons_2 z y (update I i l) / matrixCons_2 z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, matrixIdentity_915, matrixEqMatrixCons, matrixEqMatrixCons, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem matrixConsEqEquiv (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    matrixCons_2 z y (I ∘ σ) = Equiv.Perm.sign σ * matrixCons_2 z y I :=
  Matrix.det_permute' σ (matrixInProof_534 z y I)

theorem matrixConsIdentity [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : matrixCons_2 z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ matrixCons_2 z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : matrixCons_2 z y I ≠ 0 := hI
  set M := matrixInProof_534 z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have hdetImpl : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have boundedDegree_139 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdetImpl, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at boundedDegree_139
    exact hb (by simpa using (congrFun boundedDegree_139 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : matrixCons_2 z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, matrixConsIdentity_2 z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [matrixConsEqEquiv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem matrixIdentity_794 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have phiInProof_4 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, phiInProof_4, hB]

end MatrixMvPolynomialCondition_2

open MatrixMvPolynomialCondition_2

theorem matrixIdentity_53 : MatrixMvPolynomialCondition_2 := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, hUpdateRow, hI₁⟩ := matrixConsIdentity z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, hUpdateRow⟩⟩
  obtain ⟨⟨I, hIntegrableGt_2⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (matrixCons_2 z y J)
  have hpos : 0 < v (matrixCons_2 z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, hUpdateRow⟩)
  have hI : matrixCons_2 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixInProof_534 z y I)⁻¹ j.succ k.succ, fun j => (matrixInProof_534 z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have mulLeAdd : ∑ k, (Matrix.of fun j k : Fin n => (matrixInProof_534 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixInProof_534 z y I)⁻¹ j.succ 0 * z l =
        ((matrixInProof_534 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [mulLeAdd, matrixConsIdentity_2 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, hIntegrableGt_2]⟩
  · have hdetImpl := matrixIdentity_794 (matrixInProof_534 z y I) (by rwa [matrixEqMatrixCons])
    have hEvalLeSingle : matrixInProof_534 z y I 0 0 = z b := by simp [matrixInProof_534, hIntegrableGt_2]
    rw [matrixEqMatrixCons, hEvalLeSingle] at hdetImpl
    rw [← hdetImpl, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (matrixCons_2 z y J)).bddAbove I) (v.nonneg _)

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
