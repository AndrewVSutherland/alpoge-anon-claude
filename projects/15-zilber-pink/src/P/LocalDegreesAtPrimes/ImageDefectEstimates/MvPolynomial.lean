import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubDegCondition_5
universe u

def mvPolynomialInProof_275 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem matrixIdentity_547 (F : Type) [Field F] (e : ℕ) :
    reindexMatrix F (mvPolynomialInProof_275 e) * intMatrixCast F (inclRightMatrix (Fin 1) (Fin e)) = intMatrixCast F (PadicValIntPureTheory.renameLeAdd e) := by
  ext k j
  simp [Matrix.mul_apply, reindexMatrix, inclRightMatrix, BinaryForms.linearMulMatrix, mvPolynomialInProof_275]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem matrixEqOne_69 (F : Type) [Field F] (e : ℕ) :
    (intMatrixCast F (inclRightMatrix (Fin 1) (Fin e))).transpose * intMatrixCast F (inclRightMatrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMatrix, Matrix.one_apply, eq_comm]

theorem comapSubmoduleEqA_4 {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).comap t = A := by
  rw [SubmoduleSystem.Sub.algebraMapEqI]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (⊥ : M.Sub κ).map s := SubmoduleSystem.Sub.monoIdentity s ((SubmoduleSystem.Sub.galoisConnectionSub_2 t).l_u_le ⊥)
    _ = ⊥ := SubmoduleSystem.Sub.subEqBot_2 s

theorem cardLeAdd_14 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * lamBinEntropy (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, lamBinEntropy]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end SubDegCondition_5

open SubDegCondition_5 in
theorem matrixSubmoduleSystem : SubDegCondition_5 := by
  intro A e S hS
  have hY : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))) := SubmoduleSystem.GeneratedBy.map _ hS
  have hX : S.map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e)) =
      (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))).map (reindexMatrix A.F (mvPolynomialInProof_275 e)) := by
    rw [SubmoduleSystem.Sub.hIdentity, matrixIdentity_547]
  have cut := A.dg.cut _ hY
  rw [comapSubmoduleEqA_4 (matrixEqOne_69 A.F e)] at cut
  have left := A.dg.nonpos _ (SubmoduleSystem.GeneratedBy.map (intMatrixCast A.F (projLeftMatrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix (Fin 1) (Fin e)) (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := cardLeAdd_14 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
