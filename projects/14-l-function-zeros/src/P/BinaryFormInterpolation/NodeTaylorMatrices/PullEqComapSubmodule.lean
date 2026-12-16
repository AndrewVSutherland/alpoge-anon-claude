module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.AevalIdentity
public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.BinaryFormInterpolation.NodeTaylorMatrices.CastLEIff
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.RangeEqMul

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation ArtinLSeries.NodeInterpolation.TaylorMatrix

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

private theorem polynomialEqCoeff_17 (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem polynomialNodeLeK (node : Fin k → ℤ) : (polynomialNode_2 node).natDegree ≤ k := by
  unfold polynomialNode_2
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem polynomialLtMul_2 (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * polynomialNode_2 node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := polynomialNode_2 node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (polynomialNode_2 node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (polynomialNodeLeK node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem aevalIdentityEqMatrix_5 (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, aevalIdentity_6 (node v) (2 * R * k) m n * matrixInProof_162 node R n p = matrixInProof_55 node R (m', v) p := by
  simp only [aevalIdentity_6, matrixInProof_162, matrixInProof_55, Matrix.of_apply]
  rw [polynomialEqCoeff_17 (node v) _ (polynomialLtMul_2 node p), hm]

private theorem matrixEqSum_27 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (intMatrixCast ℚ s * intMatrixCast ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [intMatrixCast, Matrix.mul_apply]

theorem pullEqComapSubmodule (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (hg : ∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (subInProof_64 E.z R) = (E.sections (2 * R * k)).comap (intMatrixCast ℚ (matrixInProof_162 node R)) := by
  ext x
  rw [pull, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIff_2 E node hg hR]
  simp only [subInProof_64, SubmoduleSystem.Sub.submoduleSystemIff, BinaryForms.iffEquivIdentity, arithmeticActionIdentity_4]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      arithmeticAction A.M.W (intMatrixCast ℚ (aevalIdentity_6 (node v) (2 * R * k)) * intMatrixCast ℚ (matrixInProof_162 node R)) x m =
        arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_55 node R)) x (m', v) := by
    intro v m m' hm
    rw [arithmeticActionEqSum, arithmeticActionEqSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [matrixEqSum_27, aevalIdentityEqMatrix_5 node v m m' hm p]
    simp [intMatrixCast]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [ResidueGeometry.SubVecMulTheory.stepEqTop_5 (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory
