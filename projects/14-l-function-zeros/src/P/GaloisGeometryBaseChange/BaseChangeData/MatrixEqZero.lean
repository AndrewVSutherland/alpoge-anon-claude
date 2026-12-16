module

public import P.GaloisGeometryBaseChange.BaseChangeData.SubDeg
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.LogSum

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem torIdentity_3 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ SubmoduleSystem.Sub.comap (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have hvImpl := d.submoduleSystemEqSub_2 hS t' t
  have hc : SubmoduleSystem.Sub.comap (t' * t) (⊥ : A.M.Sub μ) = SubmoduleSystem.Sub.comap t (SubmoduleSystem.Sub.comap t' ⊥) :=
    (SubmoduleSystem.Sub.comapEqV t' t ⊥).symm
  have hle : SubmoduleSystem.Sub.comap t (⊥ : A.M.Sub κ) ≤ SubmoduleSystem.Sub.comap (t' * t) ⊥ := by
    rw [hc]; exact SubmoduleSystem.Sub.monotoneSetoid t bot_le
  have hkerImpl : S ⊓ SubmoduleSystem.Sub.comap (t' * t) ⊥ ⊓ SubmoduleSystem.Sub.comap t ⊥ = S ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have hmapImpl : (S ⊓ SubmoduleSystem.Sub.comap (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ SubmoduleSystem.Sub.comap t' ⊥ := by
    rw [hc, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (SubmoduleSystem.Sub.hIdentity t' t S).symm
  simp only [tor, hkerImpl, hmapImpl, hmm]
  linarith

theorem torIdentity_4 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    tor d S (intMatrixCast ℚ t) = A.globalImageDefect t S := by
  simp only [tor, d.integralIdentityIdentity_4 hS, ArakelovDegree.integralMapDegreeDefect, ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.rationalImage]
  ring

theorem ValuationSubringNeZeroUnitGermData.valueNonneg_29 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.globalImageDefect t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem torNonneg {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (intMatrixCast ℚ t) := by
  rw [torIdentity_4 d hS]
  exact ValuationSubringNeZeroUnitGermData.valueNonneg_29 t S

theorem ValuationSubringNeZeroUnitGermData.subIdentity_48 (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast]

theorem ValuationSubringNeZeroUnitGermData.matrixEqOne_10 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem ValuationSubringNeZeroUnitGermData.mulIdentity_45 (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast ℚ (u * t) = intMatrixCast ℚ u * intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem ValuationSubringNeZeroUnitGermData.arithmeticActionEqX_5 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ u) (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x) = x := by
  have h2 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp ((SubmoduleSystem.Sub.iffIffConst.mp h) hx)
  rw [ValuationSubringNeZeroUnitGermData.subIdentity_48, ValuationSubringNeZeroUnitGermData.matrixEqOne_10, ArithmeticProofFramework.arithmeticActionIdentity_8, ArithmeticProofFramework.arithmeticActionEqEval, ValuationSubringNeZeroUnitGermData.mulIdentity_45, ArithmeticProofFramework.arithmeticActionIdentity] at h2
  simp only [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem ValuationSubringNeZeroUnitGermData.mulEqBot [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (u * t - 1)) ⊥) :
    ArithmeticGaussianGeometry.restrictedKernel (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf] at hx
  have h1 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp hx.2
  rw [ValuationSubringNeZeroUnitGermData.mulIdentity_45, ArithmeticProofFramework.arithmeticActionIdentity, ValuationSubringNeZeroUnitGermData.arithmeticActionEqX_5 t u h hx.1] at h1
  simpa only [SubmoduleSystem.Sub.subEqBot_3] using h1

theorem ValuationSubringNeZeroUnitGermData.evalDistinctEqBot_2 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (u * t - 1)) ⊥) :
    ArithmeticGaussianGeometry.restrictedKernel u (ArithmeticGaussianGeometry.rationalImage t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy.1
  have h1 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp hy.2
  rw [ValuationSubringNeZeroUnitGermData.arithmeticActionEqX_5 t u h hx] at h1
  simp only [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem evalDistinctIdentity_14 [DecidableEq ι] {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (u * t - 1)) ⊥) :
    A.globalImageDefect t S = 0 ∧ A.globalImageDefect u (ArithmeticGaussianGeometry.rationalImage t S) = 0 := by
  have hl : ∀ ℓ, A.localImageDefectENNReal ℓ u (ArithmeticGaussianGeometry.rationalImage t S) = 0 ∧ A.localImageDefectENNReal ℓ t S = 0 := by
    intro ℓ
    have hm := ArithmeticGaussianGeometry.relEqEvalDistinct ℓ u t S
    rw [MatrixDegreeCalculus.grpOverComapSubmoduleEq ℓ (t' := 1) (by rw [← ValuationSubringNeZeroUnitGermData.subIdentity_48]; exact h),
      ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S, ValuationSubringNeZeroUnitGermData.mulEqBot t u h,
      ValuationSubringNeZeroUnitGermData.evalDistinctEqBot_2 t u h, ArithmeticGaussianGeometry.subEqBot,
      (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨MatrixDegreeCalculus.valueEqZero_331 fun ℓ => (hl ℓ).2, MatrixDegreeCalculus.valueEqZero_331 fun ℓ => (hl ℓ).1⟩

theorem matrixEqZero_163 [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.IsStepGenerated S)
    (hS' : A.IsStepGenerated S') (t' : Matrix ι κ ℤ) (h : ArithmeticGaussianGeometry.rationalImage t' S' ≤ S) :
    A.globalImageDefect (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (directSumSubspace S S') = 0 := by
  classical
  have himgImpl : ArithmeticGaussianGeometry.rationalImage (1 : Matrix ι ι ℤ) S = S := by
    simp only [ArithmeticGaussianGeometry.rationalImage, ValuationSubringNeZeroUnitGermData.matrixEqOne_10, SubmoduleSystem.Sub.matrixEqS]
  apply MatrixDegreeCalculus.valueEqZero_331
  intro ℓ
  have hp := MatrixDegreeCalculus.fromColsIdentity_2 ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [himgImpl]; exact h)
  rw [ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end ArtinLSeries.NodeInterpolation
