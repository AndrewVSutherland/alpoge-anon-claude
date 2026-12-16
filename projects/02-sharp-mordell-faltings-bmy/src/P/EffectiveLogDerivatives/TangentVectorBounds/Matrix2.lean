import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2

namespace Arithmetic.TangentVectorBounds

open Matrix

namespace MatrixCastAddCondition

variable {F : Type} [Field F] {m s : ℕ}

lemma natAddNeCastAdd_2 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def matrixInProof_74 (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma matrixEqCastAdd_3 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, matrixInProof_74 k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [matrixInProof_74, ite_smul, Finset.sum_ite_eq']

lemma matrixEqOne_107 (k : Fin m) (c : Fin s → F) : matrixInProof_74 k c (Fin.castAdd s k) = 1 := by
  simp [matrixInProof_74]

lemma updateRowEqDet (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← matrixEqCastAdd_3, det_updateRow_sum, matrixEqOne_107, one_smul]

lemma detEqUpdateCol_3 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end MatrixCastAddCondition

open MatrixCastAddCondition in
theorem matrixCastAdd : MatrixCastAddCondition := by
  intro F _ m s k d M c hd mulLeAdd
  set matrixInProof_23 := Fin.castAdd s k
  set M' := M.updateRow matrixInProof_23 (M matrixInProof_23 + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = matrixInProof_23
    · subst hr
      have hNeInProof : matrixInProof_23 ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, hNeInProof,
        if_false]
      simp [natAddNeCastAdd_2]
    · simp [M', updateRow_ne hr, hd i hi]
  have hCoeffIdentity_28 : ∀ j, j ≠ matrixInProof_23 → M' matrixInProof_23 j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using mulLeAdd b
  have hkkImpl : M' matrixInProof_23 matrixInProof_23 = M matrixInProof_23 matrixInProof_23 + ∑ a, c a * M (Fin.natAdd m a) matrixInProof_23 := by
    simp [M', Finset.sum_apply]
  rw [← updateRowEqDet k c M, detEqUpdateCol_3 M' matrixInProof_23 hCoeffIdentity_28, hkkImpl]
  set M'' := M'.updateCol matrixInProof_23 (Pi.single matrixInProof_23 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, matrixInProof_23, Pi.single_apply, natAddNeCastAdd_2]
    · have hNeInProof : Fin.castAdd s i ≠ matrixInProof_23 := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne hNeInProof, hcol i hi, natAddNeCastAdd_2]
  have h11Impl : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, matrixInProof_23, Pi.single_apply, hr, diagonal_apply]
    · have hNeInProof : Fin.castAdd s i ≠ matrixInProof_23 := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne hNeInProof, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne hNeInProof, hcol i hi, diagonal_apply, hr]
  have memComplSingletonIff_2 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ matrixInProof_23 := natAddNeCastAdd_2 _ _
    have ha : Fin.natAdd m a ≠ matrixInProof_23 := natAddNeCastAdd_2 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, h11Impl, memComplSingletonIff_2, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end Arithmetic.TangentVectorBounds
