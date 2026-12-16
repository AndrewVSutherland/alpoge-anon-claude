module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace HcomapIteSelfTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def toFunInl_3 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem matrixEqOne_41 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : reindexMatrix L σ * reindexMatrix L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem matrixEqSupportMonomial (e : ℕ) :
    reindexMatrix L (toFunInl_3 e).symm * (inclRightMatrix Unit (Fin e)).map (Int.castRingHom L) = BinaryForms.linearMulMatrix (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, reindexMatrix, inclRightMatrix, Matrix.map_apply, BinaryForms.linearMulMatrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [toFunInl_3]
    exact (ite_self _).symm
  | succ i =>
    simp [toFunInl_3]
    by_cases hij : j = i
    · subst hij; simp
    · have hNeInProof : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, hNeInProof]

omit [NumberField L] [IsGalois ℚ L] in
theorem matrixEqSupportMonomial_3 (e : ℕ) :
    (projLeftMatrix Unit (Fin e)).map (Int.castRingHom L) * reindexMatrix L (toFunInl_3 e) = BinaryForms.monomialRow ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, reindexMatrix, projLeftMatrix, Matrix.map_apply, BinaryForms.monomialRow, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [toFunInl_3]
  | succ i => simp [toFunInl_3]

theorem finInProof {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem addLeSupportMonomial : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k), E.subalgebraMvPolynomial (0, 1) → ∀ e : ℕ,
    h.onePoint (E.sections (e + 1)) ≤ h.onePoint (E.sections e) + h.onePoint ((E.sections (e + 1)).map (BinaryForms.monomialRow ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := finInProof h E (e + 1)
  set S := E.sections (e + 1) with hS
  set σ := toFunInl_3 e
  have hMvPolynomialEqZero_2 : h.W.IsStepGenerated (S.map (reindexMatrix L σ)) := SubmoduleSystem.GeneratedBy.map _ hw
  have hCutEqMin := h.toExt.matrixLeComapSubmodule (κ := Unit) (κ' := Fin e) (S.map (reindexMatrix L σ)) hMvPolynomialEqZero_2
  have hreImpl : h.onePoint (S.map (reindexMatrix L σ)) = h.onePoint S := h.toExt.matrixIdentity_135 σ S hw
  have onePointInfty_2 : E.subalgebraMvPolynomial (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [BinaryForms.Data.natDegreeNeEval, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (reindexMatrix L σ)).comap ((inclRightMatrix Unit (Fin e)).map (Int.castRingHom L)) = E.sections e := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_41 σ)
      (by simpa using matrixEqOne_41 (L := L) σ.symm), SubmoduleSystem.Sub.comapEqV,
      matrixEqSupportMonomial, hS]
    exact E.toData.comapSubmoduleIdentity_5 onePointInfty_2 e
  have hmapImpl : (S.map (reindexMatrix L σ)).map ((projLeftMatrix Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (BinaryForms.monomialRow ((0 : L), (1 : L)) (e + 1)) := by
    rw [SubmoduleSystem.Sub.hIdentity, matrixEqSupportMonomial_3]
  rw [hcomap, hmapImpl, hreImpl] at hCutEqMin
  have hUnfoldIdentity : 0 ≤ h.A.globalImageDefect (idealMemAdjoin h.ω (toidealMvPowerSeries (projLeftMatrix Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (reindexMatrix L σ))) /
      Fintype.card h.D :=
    div_nonneg (WordSumSumSumCommTheory.valueNonneg_29 _ (h.submoduleSystemFinrank _ hMvPolynomialEqZero_2)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at hCutEqMin
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have differentiableOnEqExp : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left differentiableOnEqExp he
  nlinarith

end HcomapIteSelfTheory
end ZeroFreeHalfPlane.Field
