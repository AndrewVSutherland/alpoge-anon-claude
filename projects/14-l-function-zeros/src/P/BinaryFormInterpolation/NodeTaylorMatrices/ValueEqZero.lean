module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.AevalIdentity
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation ArtinLSeries.NodeInterpolation.TaylorMatrix

variable {k : ℕ} (node : Fin k → ℤ)

private theorem polynomialNodeNode : (polynomialNode_2 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem polynomialNodeEqK_2 : (polynomialNode_2 node).natDegree = k := by
  unfold polynomialNode_2
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem polynomialPolynomialNode (i j : ℕ) : (Polynomial.X ^ i * polynomialNode_2 node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((polynomialNodeNode node).pow j)

private theorem polynomialEqAdd_2 (i j : ℕ) : (Polynomial.X ^ i * polynomialNode_2 node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((polynomialNodeNode node).pow j), natDegree_X_pow,
    (polynomialNodeNode node).natDegree_pow, polynomialNodeEqK_2, Nat.mul_comm]

private theorem addIdentity_935 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (finProdFinEquivInProof_5 R p : ℕ) = p.2 + k * p.1 := rfl

theorem matrixEqZero_88 {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (finProdFinEquivInProof_5 R p : ℕ) < n) :
    matrixInProof_162 node R n p = 0 := by
  simp only [matrixInProof_162, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [polynomialEqAdd_2]
  rw [addIdentity_935] at h
  exact h

theorem matrixEqOne_70 {R : ℕ} (p : Fin (2 * R) × Fin k) : matrixInProof_162 node R (finProdFinEquivInProof_5 R p) p = 1 := by
  simp only [matrixInProof_162, Matrix.of_apply]
  rw [addIdentity_935, ← polynomialEqAdd_2]
  apply Monic.coeff_natDegree
  exact polynomialPolynomialNode ..

theorem valueEqZero_475 {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, arithmeticAction W (intMatrixCast ℚ (matrixInProof_162 node R)) x = y ∧
      ∀ p, d < (finProdFinEquivInProof_5 R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := intMatrixCast ℚ (matrixInProof_162 node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquivInProof_5 R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((matrixInProof_162 node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have htriImpl : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, matrixEqZero_88 node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := matrixEqOne_70 node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have hdetImpl : B'.det = 1 := by
    rw [det_of_isUpperTriangular htriImpl]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [hdetImpl]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have hIsUpperTriangularEqBlockTriangular : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular htriImpl
  refine ⟨fun p => arithmeticAction W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : arithmeticAction W B' (arithmeticAction W B'⁻¹ y) = arithmeticAction W B (fun p => arithmeticAction W B'⁻¹ y (e p)) := by
      rw [hB', arithmeticActionIdentity_18]
      rfl
    rw [← h2, ← arithmeticActionIdentity, hmul, arithmeticActionEqEval]
  · intro p hp
    show arithmeticAction W B'⁻¹ y (e p) = 0
    rw [arithmeticActionEqSum]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [hIsUpperTriangularEqBlockTriangular hlt, _root_.zero_smul]


end ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory
