import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A : SubmoduleMaskElimMaskData} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem arithmeticActionCastRingHom (x : ι → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast A.F (inclRightMatrix κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arithmeticActionEqSum, inclRightMatrix]

private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (intMatrixCast A.F (inclRightMatrix κ ι)) = (⊥ : A.M.Sub κ).directSum K :=
  SubmoduleSystem.Sub.aEqB fun y => by
    simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subIff_3, arithmeticActionCastRingHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem matrixIdentity_475 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
  ext
  simp

private theorem matrixEqOne_76 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMatrix κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMatrix, Matrix.one_apply]

private theorem submoduleSystemEqBot_7 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (q • inclRightMatrix κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SubmoduleSystem.Sub.subIff_3.2 ?_
  have h := SubmoduleSystem.Sub.subIff_3.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hx.2)
  rw [matrixIdentity_475, actIdentity, arithmeticActionCastRingHom] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem matrixEqLog_5 (smul : PrimesMatrixCondition_5) (split : PrimesMatrixCondition_8) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.rankLeMinpoly (q • inclRightMatrix κ ι) K = FiniteMassSubmoduleSystem.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FiniteMassSubmoduleSystem.rank (K.map (intMatrixCast A.F (inclRightMatrix κ ι))) = FiniteMassSubmoduleSystem.rank K := by
    rw [matrixEqSub_2, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.relGrpOver ℓ (q • inclRightMatrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FiniteMassSubmoduleSystem.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)), mul_assoc]
  rw [NumberFieldPrimesPlaceDegData.rankLeMinpoly, funext term, ((hasSum_log_mul_padicValInt q).mul_right (FiniteMassSubmoduleSystem.rank K)).tsum_eq, mul_comm]

theorem submoduleSystemSub_15 (smul : PrimesMatrixCondition_5) (split : PrimesMatrixCondition_8) (zero : DegSubCondition) : SubMatrixCondition := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submoduleSystemEqBot_7 hq, matrixIdentity_475, SubmoduleSystem.Sub.smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
