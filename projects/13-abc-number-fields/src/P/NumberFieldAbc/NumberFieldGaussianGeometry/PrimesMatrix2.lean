import P.NumberFieldAbc.NumberFieldGaussianGeometry.SubFromBlocks

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem matrixEqMul_32 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localImageDefectENNReal ℓ (matrixInProof_198 e t) (subInProof_51 parInProof_2 e S) =
        2 * A.localImageDefectENNReal ℓ (funcGtCardIdentity ω t) (parInProof_2.st.e ι S) := by
  classical
  have hV : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := matrixFinrankEqOne ω e
  have hV' : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := matrixFinrankEqOne_2 ω e
  have hVLeK : matrixFinrank_4 ω e κ * matrixFinrank_3 ω e κ = 1 := matrixFinrankEqOne ω e
  have hPowLePowLeftIdentity : intMatrixCast ℚ (matrixFinrank_4 ω e ι) * intMatrixCast ℚ (matrixFinrank_3 ω e ι) = 1 := by
    rw [← MatrixDegreeCalculus.castIdentity_3, hV, MatrixDegreeCalculus.oneIdentity_8]
  have hMatrixFinrankIdentity : intMatrixCast ℚ (matrixFinrank_3 ω e ι) * intMatrixCast ℚ (matrixFinrank_4 ω e ι) = 1 := by
    rw [← MatrixDegreeCalculus.castIdentity_3, hV', MatrixDegreeCalculus.oneIdentity_8]
  have hMatrixFinrankIdentity_2 : intMatrixCast ℚ (matrixFinrank_4 ω e κ) * intMatrixCast ℚ (matrixFinrank_3 ω e κ) = 1 := by
    rw [← MatrixDegreeCalculus.castIdentity_3, hVLeK, MatrixDegreeCalculus.oneIdentity_8]
  have hc := matrixFinrankEqMatrix ω e t
  set Z := ArithmeticGaussianGeometry.directSumSubspace (parInProof_2.st.e ι S) (parInProof_2.st.e ι S)
  have ha := ArithmeticGaussianGeometry.relEqEvalDistinct ℓ (matrixInProof_198 e t) (matrixFinrank_3 ω e ι) Z
  have hb := ArithmeticGaussianGeometry.relEqEvalDistinct ℓ (matrixFinrank_3 ω e κ)
      (Matrix.fromBlocks (funcGtCardIdentity ω t) 0 0 (funcGtCardIdentity ω t)) Z
  rw [ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ hV, add_zero] at ha
  rw [ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ hVLeK, zero_add] at hb
  have hkbImpl : ArithmeticGaussianGeometry.restrictedKernel (matrixFinrank_3 ω e κ)
      (ArithmeticGaussianGeometry.rationalImage (Matrix.fromBlocks (funcGtCardIdentity ω t) 0 0 (funcGtCardIdentity ω t)) Z) = ⊥ := by
    rw [ArithmeticGaussianGeometry.restrictedKernel, SubmoduleSystem.Sub.comapSubmoduleEqBot hMatrixFinrankIdentity_2, inf_bot_eq]
  rw [hkbImpl, ArithmeticGaussianGeometry.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : ArithmeticGaussianGeometry.restrictedKernel (matrixInProof_198 e t) (ArithmeticGaussianGeometry.rationalImage (matrixFinrank_3 ω e ι) Z) =
      ArithmeticGaussianGeometry.rationalImage (matrixFinrank_3 ω e ι) (ArithmeticGaussianGeometry.restrictedKernel (matrixInProof_198 e t * matrixFinrank_3 ω e ι) Z) := by
    rw [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.rationalImage, SubmoduleSystem.Sub.comapSubmoduleIdentity hMatrixFinrankIdentity hPowLePowLeftIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity hMatrixFinrankIdentity hPowLePowLeftIdentity, ArithmeticGaussianGeometry.restrictedKernel,
        ArithmeticGaussianGeometry.restrictedKernel,
      SubmoduleSystem.Sub.comapSubmoduleIdentity_3, SubmoduleSystem.Sub.comapEqV, MatrixDegreeCalculus.castIdentity_3, Matrix.mul_assoc, hMatrixFinrankIdentity, Matrix.mul_one]
  rw [hka, ArithmeticGaussianGeometry.grpOverIdentity_3 ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localImageDefectENNReal ℓ (matrixInProof_198 e t) (ArithmeticGaussianGeometry.rationalImage (matrixFinrank_3 ω e ι) Z) = _
  rw [← ha, hb, ArithmeticGaussianGeometry.localImageDefectENNReal_blockDiagonal, two_mul]

theorem matrixEqFinrank_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localImageDefectENNReal ℓ (matrixInProof_109 (ComputableIrreducibleCondition F) t) (subInProof_51 parInProof_2 e S) = 2 * finrank ℚ F * B.relGrpOver ℓ t S := by
  have h := matrixEqMul_32 parInProof_2 e ℓ (intMatrixCast (𝓞 F) t) S
  rw [matrixIdentity_228, matrixIdentity_192, ← parInProof_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit parInProof_2 e in
theorem primesMatrix_4 (finrankEqSubmodule : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S =
        A.localImageDefectENNReal ℓ (funcGtCardIdentity ω t) (finrankEqSubmodule.st.e ι S) := by
  have hp := (finrankEqSubmodule.pow ℓ).rel (B.grpOver ℓ (S.map (mvPolynomialFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
  rw [Fintype.card_fin, finrankEqSubmodule.hGrpOverIdentity_5, finrankEqSubmodule.e_op, finrankEqSubmodule.hGrpOverIdentity_5, finrankEqSubmodule.st.map,
      StableProdCongrApplyTheory.matrixOfApplyEq ω finrankEqSubmodule.b_eq] at hp
  exact hp

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
