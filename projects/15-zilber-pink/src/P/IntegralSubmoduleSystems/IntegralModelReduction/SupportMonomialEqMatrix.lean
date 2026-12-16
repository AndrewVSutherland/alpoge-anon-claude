module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

theorem supportMonomialIdentity_7 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    BinaryForms.matrixInProof_66 (g.map φ) q e = (BinaryForms.trunc O q e * BinaryForms.symPowMatrix g.adjugate e).map φ := by
  have hinv : (BinaryForms.symPowMatrix (g.map φ) e)⁻¹ = (BinaryForms.symPowMatrix g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← BinaryForms.matrixIdentity_35, ← Matrix.map_mul, ← BinaryForms.matrixIdentity_16, Matrix.adjugate_mul, hg, one_smul,
      BinaryForms.matrixEqOne_3, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold BinaryForms.matrixInProof_66
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [BinaryForms.trunc, apply_ite φ]

theorem supportMonomialMatrix_3 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    BinaryForms.matrixInProof_66 (toF (𝔽 := 𝔽) g) q e = toF (BinaryForms.trunc O q e * BinaryForms.symPowMatrix g.adjugate e) := supportMonomialIdentity_7 (algebraMap O 𝔽) hg q e

theorem matrixEqSupportMonomial_5 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = BinaryForms.toZeroMatrix ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BinaryForms.toZeroMatrix, OnePoint.elim_some]

theorem supportMonomialEqMatrix_3 {K : Type} [Field K] :
    BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BinaryForms.toZeroMatrix, OnePoint.elim_infty]

end ZeroFreeHalfPlane.Field
