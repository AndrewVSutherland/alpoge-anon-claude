module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.SubS
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev matrixInProof_514 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem arithmeticActionIdentity_124 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_514 n t)) x (k, j) = arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => x (i, j)) k := by
  simp [ArithmeticProofFramework.arithmeticActionEqSum, matrixInProof_514, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem evalDistinctIdentity_16 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    rationalImage (matrixInProof_514 n t) (existsMatrixDiagonal n S) = existsMatrixDiagonal n (rationalImage t S) := by
  refine SubmoduleSystem.Sub.ext fun y => ?_
  simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.submoduleSystemIff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (arithmeticActionIdentity_124 ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (arithmeticActionIdentity_124 ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem injectiveMatrix_28 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (matrixInProof_514 n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem logLeR (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : matrixInProof_514 n t p q ≠ 0) :
    Real.log |(matrixInProof_514 n t p q : ℝ)| ≤ r := by
  simp only [matrixInProof_514, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem logUnivIdentity_4 (n : ℕ) (t : Matrix κ ι ℤ) : logRowSupportCost (matrixInProof_514 n t) = n * logRowSupportCost t := by
  rw [logRowSupportCost, logRowSupportCost, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, matrixInProof_514, Matrix.blockDiagonal_apply, ite_and]

theorem primesENNRealIdentity_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t' (reindexSubspace e S) = A.globalImageDefectENNReal t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.submatrixIdentity_4]

theorem primesENNRealIdentity_3 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.globalImageDefectENNReal (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.globalImageDefectENNReal t S + A.globalImageDefectENNReal t' S' := by
  simp [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.localImageDefectENNReal_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem primesENNRealIdentity_6 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (matrixInProof_514 n t) (existsMatrixDiagonal n S) = n * A.globalImageDefectENNReal t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * matrixInProof_514 0 t = 1 := Subsingleton.elim _ _
    simp [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : reindexSubspace (E ι) (directSumSubspace S (existsMatrixDiagonal n S)) = existsMatrixDiagonal (n + 1) S := SubmoduleSystem.Sub.ext fun x => by
      simp only [FinSubfieldOverData.iffSub, SubmoduleSystem.Sub.directSumSubmodulesIffInl, FinSubfieldOverData.submoduleSystemIff, Fin.forall_fin_succ]
      rfl
    rw [← hE, primesENNRealIdentity_4 (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (matrixInProof_514 n t)) ?_, primesENNRealIdentity_3, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, matrixInProof_514, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem blockDiagonalApply_2 (n : ℕ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (existsMatrixDiagonal n S) :=
  ArithmeticGaussianGeometry.submoduleSystemSub_3 fun _ => h

theorem subsemiringDep.subsemiringDep_10 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') {α s : ℝ}
    (hs : A.SubSupportMonomialCondition S α s) : A.SubSupportMonomialCondition S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.cardLeFactorial e

theorem logUniv_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.IsStepGenerated S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.SubSupportMonomialCondition (existsMatrixDiagonal n (rationalImage g S)) (α - r) s) :
    A.SubSupportMonomialCondition (existsMatrixDiagonal n S) α (s + n * A.globalImageDefect g S - n * logRowSupportCost g) := by
  rw [← evalDistinctIdentity_16] at h
  have := SubSupportMonomialCondition.evalDistinctElim (α := α) (injectiveMatrix_28 n hg) (by simpa using logLeR n hr) h
  rwa [primesENNRealIdentity_6, logUnivIdentity_4, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← ArithmeticGaussianGeometry.primesENNRealIdentity (ArithmeticGaussianGeometry.summableFinrankNe g hS)] at this

def subInProof_166 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  reindexSubspace (Equiv.sumProdDistrib ι κ (Fin n)) (existsMatrixDiagonal n S)

theorem subsemiringDep_12 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : subsemiringDep (existsMatrixDiagonal n S) (subInProof_166 n S) :=
  ⟨_, rfl⟩

theorem blockDiagonalApply (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) : A.IsStepGenerated (subInProof_166 n S) :=
  ArithmeticGaussianGeometry.subInProof_16 _ (blockDiagonalApply_2 n h)

theorem elimIff_8 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (subInProof_166 n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [subInProof_166, FinSubfieldOverData.iffSub, FinSubfieldOverData.submoduleSystemIff]
  congr! 2
  ext (_ | _) <;> rfl

theorem flatIdentity_6 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (subInProof_166 n S) = existsMatrixDiagonal n (flat S) :=
  SubmoduleSystem.Sub.ext fun x => by
    simp only [FinSubfieldOverData.flatIffElim, elimIff_8, FinSubfieldOverData.submoduleSystemIff]

theorem elimIdentity_29 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    firstProjection (subInProof_166 n S) = existsMatrixDiagonal n (firstProjection S) :=
  SubmoduleSystem.Sub.ext fun x => by
    rw [FinSubfieldOverData.specIffTop]
    simp only [subInProof_166, FinSubfieldOverData.iffSub, FinSubfieldOverData.submoduleSystemIff]
    simp only [FinSubfieldOverData.specIffTop, FinSubfieldOverData.arithmeticActionEqInl]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem matrixIdentity_360 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) :
    A.globalImageDefect (projLeftMatrix _ _) (subInProof_166 n S) = n * A.globalImageDefect (projLeftMatrix ι κ) S := by
  rw [ArithmeticGaussianGeometry.primesENNRealIdentity (ArithmeticGaussianGeometry.summableFinrankNe _ (blockDiagonalApply n h)), subInProof_166,
    primesENNRealIdentity_4 (Equiv.sumProdDistrib _ _ _) (.refl _) (t := matrixInProof_514 n (projLeftMatrix ι κ)) ?_, primesENNRealIdentity_6]
  · simp [ArithmeticGaussianGeometry.primesENNRealIdentity (ArithmeticGaussianGeometry.summableFinrankNe _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [projLeftMatrix, matrixInProof_514, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
