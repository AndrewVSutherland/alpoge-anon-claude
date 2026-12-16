import P.LocalDegreesAtPrimes.ImageDefectBasics.MatrixSubCondition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

namespace MatrixSubCondition_4

theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • intMatrixCast F s) * intMatrixCast F g = 1 := by
  have hmul : intMatrixCast F s * intMatrixCast F g = (c : F) • 1 := by
    calc intMatrixCast F s * intMatrixCast F g = intMatrixCast F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end MatrixSubCondition_4

theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCondition) : MatrixSubCondition_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgImpl := A.dg.evalDistinct g S hS (MatrixSubCondition_4.injectiveMulVec_2 hc hs)
  have differentiableOnEqExp := mul_le_mul_of_nonneg_left (MatrixDegreeCalculus.logBound_122 hq) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  rw [addLeCard, SubmoduleSystem.Sub.comapSubmoduleEqBot (MatrixSubCondition_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubMatrixCondition_2

theorem arithmeticActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction W (intMatrixCast R (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

theorem arithmeticActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arithmeticAction W (intMatrixCast R (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arithmeticActionEqSum, intMatrixCast, inclRightMatrix]

theorem submoduleSystemIdentity_41 (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (projLeftMatrix ι κ)) (⊥ : A.M.Sub ι) =
      SubmoduleSystem.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (intMatrixCast A.F (inclRightMatrix ι κ))) := by
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqBot_3,
    Submodule.mem_bot, arithmeticActionEqInl_2, arithmeticActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end SubMatrixCondition_2

open SubMatrixCondition_2 in
theorem cutDirectSumSubmodules : ∀ (_ : DegSubCondition), SubMatrixCondition_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerImpl := A.dg.directSumSubmodules (⊥ : A.M.Sub ι) (X.comap (intMatrixCast A.F (inclRightMatrix ι κ))) (SubmoduleSystem.GeneratedBy.bot ι)
      (SubmoduleSystem.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerImpl
  rw [addLeCard, submoduleSystemIdentity_41, hkerImpl]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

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

private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (intMatrixCast A.F (inclRightMatrix κ ι)) =
    (⊥ : A.M.Sub κ).directSum K :=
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
private theorem matrixIdentity_475 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (q • t) =
    (q : A.F) • intMatrixCast A.F t := by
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

private theorem matrixEqLog_5 (smul : PrimesMatrixCondition_5) (split : PrimesMatrixCondition_8) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.rankLeMinpoly (q • inclRightMatrix κ ι) K = FiniteMassSubmoduleSystem.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FiniteMassSubmoduleSystem.rank (K.map (intMatrixCast A.F (inclRightMatrix κ ι))) = FiniteMassSubmoduleSystem.rank K := by
    rw [matrixEqSub_2, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.relGrpOver ℓ (q • inclRightMatrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FiniteMassSubmoduleSystem.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)), mul_assoc]
  rw [NumberFieldPrimesPlaceDegData.rankLeMinpoly, funext term, ((hasSum_log_mul_padicValInt q).mul_right (FiniteMassSubmoduleSystem.rank K)).tsum_eq,
      mul_comm]

theorem submoduleSystemSub_15 (smul : PrimesMatrixCondition_5) (split : PrimesMatrixCondition_8) (zero : DegSubCondition) : SubMatrixCondition := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submoduleSystemEqBot_7 hq, matrixIdentity_475,
      SubmoduleSystem.Sub.smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end
