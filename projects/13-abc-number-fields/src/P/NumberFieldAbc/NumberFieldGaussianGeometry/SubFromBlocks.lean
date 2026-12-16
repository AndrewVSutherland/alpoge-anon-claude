import P.NumberFieldAbc.NumberFieldGaussianGeometry.Matrix

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

private theorem comapSubmoduleEqSubmoduleSystem_2 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.comap a).directSum (X'.comap a') = SubmoduleSystem.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.directSum X') :=
  SubmoduleSystem.Sub.ext fun x => by
    simp only [SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add]
    rfl

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def subInProof_51 (S : B.M.Sub ι) : A.M.Sub (ι × ComputableIrreducibleCondition F) :=
  ArithmeticGaussianGeometry.rationalImage (matrixFinrank_3 ω e ι) (ArithmeticGaussianGeometry.directSumSubspace (parInProof_2.st.e ι S) (parInProof_2.st.e ι S))

omit [Fintype κ] in
private theorem submoduleSystemEqBot_3 :
    SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixFinrank_3 ω e ι)) (⊥ : A.M.Sub (ι × ComputableIrreducibleCondition F)) = ⊥ := by
  classical
  exact SubmoduleSystem.Sub.comapSubmoduleEqBot (by rw [← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne, MatrixDegreeCalculus.oneIdentity_8])

omit [Fintype κ] in
private theorem submoduleSystemIdentity_30 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SubmoduleSystem.Sub.map (intMatrixCast ℚ (matrixFinrank_3 ω e ι)) Z =
        SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SubmoduleSystem.Sub.comapSubmoduleIdentity (by rw [← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne_2, MatrixDegreeCalculus.oneIdentity_8])
    (by rw [← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne, MatrixDegreeCalculus.oneIdentity_8]) Z

private theorem evalDistinctIdentity_13 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    ArithmeticGaussianGeometry.directSumSubspace (ArithmeticGaussianGeometry.rationalImage t X) (ArithmeticGaussianGeometry.rationalImage t X) =
        ArithmeticGaussianGeometry.rationalImage (Matrix.fromBlocks t 0 0 t) (ArithmeticGaussianGeometry.directSumSubspace X X) := by
  dsimp only [ArithmeticGaussianGeometry.directSumSubspace, ArithmeticGaussianGeometry.rationalImage]
  rw [MatrixDegreeCalculus.matrixIdentity_140, SubmoduleSystem.Sub.directSumSubmodulesIdentity_6]

theorem subEqEvalDistinct (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subInProof_51 parInProof_2 e (S.map (mvPolynomialFractionRing t) : B.M.Sub κ) =
        ArithmeticGaussianGeometry.rationalImage (matrixInProof_198 e t) (subInProof_51 parInProof_2 e S) := by
  unfold subInProof_51
  rw [parInProof_2.st.map, StableProdCongrApplyTheory.matrixOfApplyEq ω parInProof_2.b_eq, ← MatrixDegreeCalculus.evalDistinctIdentity,
      ← matrixFinrankEqMatrix,
    MatrixDegreeCalculus.evalDistinctIdentity]
  exact congrArg _ (evalDistinctIdentity_13 _ _)

theorem matrixEqEvalDistinct_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    subInProof_51 parInProof_2 e (S.map (intMatrixCast F t) : B.M.Sub κ) =
        ArithmeticGaussianGeometry.rationalImage (matrixInProof_109 (ComputableIrreducibleCondition F) t) (subInProof_51 parInProof_2 e S) := by
  have h : (intMatrixCast F t : Matrix κ ι F) = mvPolynomialFractionRing (intMatrixCast (𝓞 F) t) := by ext; simp [mvPolynomialFractionRing, intMatrixCast]
  rw [h, subEqEvalDistinct, matrixIdentity_228]

theorem matrixEqProdCongr (f : ι ≃ κ) (S : B.M.Sub ι) :
    subInProof_51 parInProof_2 e (S.map (reindexMatrix F f) : B.M.Sub κ) =
      ArithmeticGaussianGeometry.reindexSubspace (f.prodCongr (Equiv.refl (ComputableIrreducibleCondition F))) (subInProof_51 parInProof_2 e S) := by
  rw [← StableProdCongrApplyTheory.applyIteCastEq, matrixEqEvalDistinct_2, StableProdCongrApplyTheory.prodCongrIdentity, ArithmeticGaussianGeometry.rationalImage,
    StableProdCongrApplyTheory.applyIteCastEq]

theorem comapSubmoduleEqSubmoduleSystem (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    subInProof_51 parInProof_2 e (S.comap (intMatrixCast F t) : B.M.Sub ι) =
      SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_109 (ComputableIrreducibleCondition F) t)) (subInProof_51 parInProof_2 e S) := by
  classical
  have hV := matrixFinrankEqMatrix ω e (intMatrixCast (𝓞 F) t)
  rw [matrixIdentity_192, matrixIdentity_228] at hV
  have hN : Matrix.fromBlocks (matrixInProof_109 (Fin (finrank ℚ F)) t) 0 0 (matrixInProof_109 (Fin (finrank ℚ F)) t) *
      matrixFinrank_4 ω e ι = matrixFinrank_4 ω e κ * matrixInProof_109 (ComputableIrreducibleCondition F) t := by
    calc _ = matrixFinrank_4 ω e κ * (matrixFinrank_3 ω e κ * Matrix.fromBlocks
          (matrixInProof_109 (Fin (finrank ℚ F)) t) 0 0
            (matrixInProof_109 (Fin (finrank ℚ F)) t)) * matrixFinrank_4 ω e ι := by
          rw [← Matrix.mul_assoc, matrixFinrankEqOne, Matrix.one_mul]
      _ = matrixFinrank_4 ω e κ * matrixInProof_109 (ComputableIrreducibleCondition F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrixFinrankEqOne_2,
              Matrix.mul_one]
  unfold subInProof_51
  dsimp only [ArithmeticGaussianGeometry.directSumSubspace, ArithmeticGaussianGeometry.rationalImage]
  rw [parInProof_2.st.comap, StableProdCongrApplyTheory.matrixOfApplyEq_2, comapSubmoduleEqSubmoduleSystem_2, ← MatrixDegreeCalculus.matrixIdentity_140,
      submoduleSystemIdentity_30,
    submoduleSystemIdentity_30, SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapEqV, ← MatrixDegreeCalculus.castIdentity_3, ← MatrixDegreeCalculus.castIdentity_3, hN]

theorem submoduleSystemEqMatrix (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subInProof_51 parInProof_2 e (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : B.M.Sub κ)) =
      ArithmeticGaussianGeometry.restrictedKernel (matrixInProof_198 e t) (subInProof_51 parInProof_2 e S) := by
  have hX : parInProof_2.st.e ι (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : B.M.Sub κ)) =
      ArithmeticGaussianGeometry.restrictedKernel (funcGtCardIdentity ω t) (parInProof_2.st.e ι S) := by
    rw [map_inf, parInProof_2.st.comap, map_bot, StableProdCongrApplyTheory.matrixOfApplyEq ω parInProof_2.b_eq]
    rfl
  have hZImpl : ArithmeticGaussianGeometry.directSumSubspace (ArithmeticGaussianGeometry.restrictedKernel (funcGtCardIdentity ω t) (parInProof_2.st.e ι S))
      (ArithmeticGaussianGeometry.restrictedKernel (funcGtCardIdentity ω t) (parInProof_2.st.e ι S)) =
      ArithmeticGaussianGeometry.restrictedKernel (matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardIdentity ω t) 0 0 (funcGtCardIdentity ω t))
        (ArithmeticGaussianGeometry.directSumSubspace (parInProof_2.st.e ι S) (parInProof_2.st.e ι S)) := by
    dsimp only [ArithmeticGaussianGeometry.directSumSubspace, ArithmeticGaussianGeometry.restrictedKernel]
    rw [MatrixDegreeCalculus.castIdentity_3, ← SubmoduleSystem.Sub.comapEqV, submoduleSystemEqBot_3,
      MatrixDegreeCalculus.matrixIdentity_140, MatrixDegreeCalculus.directSumSubmodulesEqComap_2]
  unfold subInProof_51
  rw [hX, hZImpl, matrixFinrankEqMatrix, MatrixDegreeCalculus.evalDistinctIdentity_4]

theorem finrankIdentity_10 (S : B.M.Sub ι) : FiniteMassSubmoduleSystem.rank (subInProof_51 parInProof_2 e S) =
    2 * (finrank ℚ F : ℝ) * FiniteMassSubmoduleSystem.rank S := by
  have h := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (matrixFinrank_3 ω e ι)) (ArithmeticGaussianGeometry.directSumSubspace (parInProof_2.st.e ι S) (parInProof_2.st.e ι S))
  rw [submoduleSystemEqBot_3, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero, FiniteMassSubmoduleSystem.rank_directSum, parInProof_2.st.logLeNatAbs,
    Fintype.card_fin] at h
  rw [subInProof_51, ArithmeticGaussianGeometry.rationalImage, ← h]
  ring

theorem wordInProof_2 {S : B.M.Sub ι} (hS : B.IsStepGenerated S) : A.IsStepGenerated (subInProof_51 parInProof_2 e S) :=
  ArithmeticGaussianGeometry.subInProof_16 _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (parInProof_2.word ι S hS) (parInProof_2.word ι S hS))

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
