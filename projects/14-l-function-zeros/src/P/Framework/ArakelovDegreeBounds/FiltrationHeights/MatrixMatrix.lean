module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open BinaryForms SubmoduleSystem.Sub
variable {k : ℕ}

def matrixInProof_95 (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => polyMulMatrix (X ^ (p.2 : ℕ)) e e' r p.1

def matrixMatrix_9 (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, rowPolynomial (existsIsUnitFactorial v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemEqSub_3 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((SubmoduleSystem.Sub.pi S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (matrixInProof_76 K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, matrixInProof_76]
  refine le_antisymm (SubmoduleSystem.Sub.comapSubmoduleIff.2 ?_) (iSup_le fun j => ?_)
  · rw [productSubmodulesEqUniv]
    refine univLeB _ _ (matrixEqOne_32 K ι J) fun j => SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_
    rw [SubmoduleSystem.Sub.hIdentity, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ (matrixLeProductSubmodules S j)
variable (D : Data M k) {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem submoduleSystemIdentity_19 (e e' : ℕ) :
    D.generatedSections e e' = (SubmoduleSystem.Sub.pi fun _ : Fin (e' - e + 1) => D.sections e).map (intMatrixCast K (matrixInProof_95 e e')) := by
  rw [Data.generatedSections, ← submoduleSystemEqSub_3]
  congr 1
  ext
  simp [matrixInProof_95, polyMulMatrix, ← pow_add, coeff_X_pow, apply_ite]
theorem matrixIdentity_809 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (e e' : ℕ) :
    intMatrixCast K (polyMulMatrix (matrixMatrix_9 existsIsUnitFactorial D.R) e e') = polyMulMatrix D.vanishingPoly e e' := by
  have h : (matrixMatrix_9 existsIsUnitFactorial D.R).map (Int.castRingHom K) = D.vanishingPoly := by
    simp [matrixMatrix_9, Data.vanishingPoly, rowPolynomial, Polynomial.map_prod, hg]
  ext r i
  simp only [intMatrixCast, Matrix.map_apply, polyMulMatrix, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem stepEqSubmoduleSystem_2 [Infinite K] (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.sumR) :
    (D.saturatedFiltration.fiber (p.1, p.2)).step (D.sumR - j) =
      (((SubmoduleSystem.Sub.pi fun _ => D.sections (j + 1)).map (intMatrixCast K (matrixInProof_95 (j + 1) (j + 1 + 2 * D.sumR)))).comap
        (intMatrixCast K (polyMulMatrix (matrixMatrix_9 existsIsUnitFactorial D.R) (j + 1) (j + 1 + 2 * D.sumR)))).map
          (intMatrixCast K (monomialRow p (j + 1))) := by
  have he : monomialRow ((p.1 : K), (p.2 : K)) (j + 1) = intMatrixCast K (monomialRow p (j + 1)) := by
    ext; simp [monomialRow]
  have hi : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.stepIdentity_4, hi, D.isSaturatedIdentity _ hp, Data.saturatedHullFamily,
    min_eq_left (by omega), submoduleSystemIdentity_19, matrixIdentity_809 D hg, he]
end Field

theorem matrixInProof_300 (e e' : ℕ) : StepLogCondition_2 (intMatrixCast ℚ (matrixInProof_95 e e')) 1 := by
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, matrixInProof_95, polyMulMatrix, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem maxNatAbsInProof (p : ℤ × ℤ) (j : ℕ) :
    StepLogCondition_2 (intMatrixCast ℚ (monomialRow p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [intMatrixCast, Matrix.map_apply, monomialRow]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : ArithmeticGaussianGeometry} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)

theorem matrixMatrixLePow (i : ℕ) :
    |(matrixMatrix_9 E.existsIsUnitFactorial E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.sumR) := by
  have hH : ∀ v a b, |E.existsIsUnitFactorial v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, rowPolynomial (E.existsIsUnitFactorial v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact RedDisjointEmptyLeftTheory.coeffLePow_4 ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem matrixMatrixMatrix (e e' : ℕ) :
    StepLogCondition_2 (intMatrixCast ℚ (polyMulMatrix (matrixMatrix_9 E.existsIsUnitFactorial E.R) e e')) ((2 * E.H) ^ (2 * E.sumR)) := by
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, polyMulMatrix, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast matrixMatrixLePow E _
  · simp
end ResTrivTheory
end ArithmeticProofFramework
