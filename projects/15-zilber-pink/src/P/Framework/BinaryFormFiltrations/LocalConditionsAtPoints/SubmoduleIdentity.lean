module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Matrix
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BlocksSub
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ}

def supportMemIdeal (H : Matrix (Fin 3) (Fin 3) K) : MvPolynomialMatrixCarrier K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem matrixIdentity_159 (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : supportMemIdeal H (natDegreeNeEval l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [supportMemIdeal, natDegreeNeEval, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem coeffLeD_4 {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem coeffLeD (H : Matrix (Fin 3) (Fin 3) K) (F : MvPolynomialMatrixCarrier K) (d : ℕ) :
    ((supportMemIdeal H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [supportMemIdeal, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine coeffLeD_4 hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [supportMemIdeal]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev MatrixCoeffCarrier (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixInProof_371 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → MvPolynomialMatrixCarrier K) : Matrix (MatrixCoeffCarrier q) ι K := fun a j =>
  ((supportMemIdeal H (f j)).coeff a.1).coeff a.2
def matrixInProof_276 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (MatrixCoeffCarrier q) (ProjectiveVarietiesCondition n) K := matrixInProof_371 H q fun m => optionEquivLeftEqZero K m.1

theorem matrixIdentity_321 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → MvPolynomialMatrixCarrier K}
    (hf : ∀ j, (f j).IsHomogeneous n) : matrixInProof_276 H q n * matrixInProof_305 f n = matrixInProof_371 H q f := by
  ext a j
  conv_rhs => rw [matrixInProof_371, fEqCoeff_2 (hf j)]
  simp only [Matrix.mul_apply, matrixInProof_276, matrixInProof_371, matrixInProof_305, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def submoduleIdentity (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (MatrixCoeffCarrier q) :=
  ComapEqTruncTheory.subInProof_55 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixCoeffCarrier q)) fun d => A (d + 1)

theorem submoduleIdentityIffAdd {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (submoduleIdentity q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  ComapEqTruncTheory.iffApp _

theorem submoduleIdentityEqRange (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    subInProof_50 (submoduleIdentity q A) = ∑ d ∈ Finset.range q, subInProof_50 (A (d + 1)) := by
  rw [submoduleIdentity, sumIdentity_135 (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixCoeffCarrier q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => subInProof_50 (A (d + 1))) q

theorem submoduleIdentityIdentity {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, submoduleIdentity q (A v) = submoduleIdentity q fun e => ⨅ v, A v e := by
  simp only [submoduleIdentity, ComapEqTruncTheory.subInProof_55, FiniteMassSubmoduleSystem.comap_iInfImpl]; exact iInf_comm

theorem degreeEqPow_2 {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : MvPolynomialMatrixCarrier K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (supportMemIdeal H (natDegreeNeEval l ^ j * F)).coeff d = rowPolynomial g 0 ^ j * f := by
  have hlinImpl : supportMemIdeal H (natDegreeNeEval l) = X * C (C c * rowPolynomial g 0) := by
    rw [matrixIdentity_159, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, hlinImpl, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hjd
  · refine ⟨C (c ^ j) * (supportMemIdeal H F).coeff (d - j), submoduleInProof_28.degreeLtE ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := coeffLeD H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem matrixLeSubmoduleIdentity {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (subInProof_63 g z R n).map (matrixInProof_276 H q n) ≤ submoduleIdentity q (submoduleInProof_28.maximalIdealMembership g' fun j => z.step (R - j)) := by
  rw [subInProof_63, SubmoduleSystem.Sub.hIdentity, matrixIdentity_376, matrixIdentity_321 H q fun m => isHomogeneousInProof_12 g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (iffEquivIdentity _ x).1 hx
  have hsum : arithmeticAction M.W (matrixInProof_371 H q fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) x =
      ∑ m, fun a => matrixInProof_371 H q (fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) a m • x m := by
    funext a; rw [arithmeticActionEqSum, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => submoduleIdentityIffAdd.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := degreeEqPow_2 hl (m.1 0) (natDegreeNeEval (g 1) ^ m.1 1 * natDegreeNeEval (g 2) ^ m.1 2) d
  have hvImpl : (fun i : Fin (d + 1) => matrixInProof_371 H q (fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) ⟨d, i⟩ m • x m) =
      submoduleInProof_28.inlIdentity ((d : ℕ) + 1) (rowPolynomial g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [matrixInProof_371, submoduleInProof_28.inlIdentity, mvPolynomialMatrix_2, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [hvImpl]
  refine submoduleInProof_28.inlIdentityMembership hg' _ (fun r hr => SubmoduleSystem.Sub.iffIffConst.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
