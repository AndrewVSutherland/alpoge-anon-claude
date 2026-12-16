import P.SiegelModularVarieties.ThetaCharacteristicMaps.SubMembershipMatrixCondition
import P.FaltingsHeightBounds.SiegelReductionConstants.MatrixPosDefCondition
import P.ThetaIntegralModels.ThetaConstants.Matrix5
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5
import P.ThetaIntegralModels.ThetaConstants.Matrix2
import P.FaltingsHeightBounds.SiegelReductionConstants.Arithmetic

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.N
open Arithmetic.AbelianHeights Matrix Complex

variable {g : ℕ}

theorem distBound_6 {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem logBound_8 (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : Pt g, matrixInProof_70 γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [matrixInProof_70, matrixInProof_98, matrixInProof_79]

theorem existsArithmeticAction (τ : Pt g) (hτ : τ ∈ pNeEval g) : ∃ γ : submoduleAddSubmonoid g, MatrixDiagonalCondition (arithmeticActionImpl γ.1 τ) := by
  have hA := castToBlocks_2 g
  obtain ⟨γ₀, m₀, hmax⟩ := eqZeroOrPosOneMem g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, hMulLeMulOfNonnegLeftIdentity_7⟩ := PosDefIsUnitTheory.DependsOnMeasureCondition.succInProof_3 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := PosDefIsUnitTheory.DependsOnMeasureCondition.matrixInvEqLeftInv g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := logBound_8 (Matrix.of fun i j => -round (matrixInProof_70 (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ).map im = PosDefIsUnitTheory.DependsOnMeasureCondition.congr U ((matrixInProof_70 γ₀ τ).map im) := by
    have f₁ : matrixInProof_70 (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [PosDefIsUnitTheory.DependsOnMeasureCondition.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, fun i hi => ?_, i₂.trans hMulLeMulOfNonnegLeftIdentity_7⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := PosDefIsUnitTheory.DependsOnMeasureCondition.matrixMatrixIdentity_4 g
  have h1 := matrixEqDet_7 m₃ s₂
  rw [show (matrixInProof_238 γ₃ (matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((matrixInProof_70 γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, PosDefIsUnitTheory.DependsOnMeasureCondition.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (distBound_6 d j1Impl j2Impl rfl).symm.trans (congrFun (congrFun (i₂.trans hMulLeMulOfNonnegLeftIdentity_7) 0) 0).symm
  have h6Impl := abs_le.1 (r₂ 0 0)
  have h7 := hPowerSeriesGt 0
  rw [← h3] at h2
  change ((matrixInProof_294 γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (matrixInProof_70 (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 h6Impl
  have h8Impl : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem polynomialIdentity_44 {τ : Pt g} (h : MatrixDiagonalCondition τ) : MatrixIsSymmHermiteHermiteData (1 / polynomialIdentity g) τ := by
  obtain ⟨hs, hr, ν, d, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, j0Impl, hMulLeMulOfNonnegLeftIdentity_7⟩ := h
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.MatrixDiagonalCondition_2.mulBoundInProof_134 ⟨ν, d, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, hMulLeMulOfNonnegLeftIdentity_7⟩
  have e : 1 / (polynomialIdentity g : ℝ) = 1 / (Arithmetic.MatrixConditionSubmonoidSingleData.arithmeticInProof_140 g : ℝ) / 2 := by
    rw [show polynomialIdentity g = 2 * Arithmetic.MatrixConditionSubmonoidSingleData.arithmeticInProof_140 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (Arithmetic.MatrixConditionSubmonoidSingleData.arithmeticInProof_140 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (Arithmetic.MatrixConditionSubmonoidSingleData.arithmeticInProof_140 g : ℝ) = c at b1Impl b2Impl b3Impl hp
  simp only [Matrix.map_apply] at b1Impl b2Impl b3Impl
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun hMulLeMulOfNonnegLeftIdentity_7 _) _).trans (distBound_6 d j1Impl j2Impl rfl)
    have := b2Impl ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [j0Impl ⟨0, i.pos⟩ rfl]
  · nlinarith [b3Impl i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [b1Impl m, mul_nonneg hp h0]

theorem polynomialIdentity_11 : ArithmeticActionPolynomialIdentity := fun _ => ⟨existsArithmeticAction, fun _ => polynomialIdentity_44⟩

end SiegelModularVarieties.N
