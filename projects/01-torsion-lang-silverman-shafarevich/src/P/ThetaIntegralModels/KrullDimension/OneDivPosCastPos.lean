module
public import P.ThetaIntegralModels.ThetaConstants.MatrixToBlocksFromBlocks
public import P.FaltingsHeightBounds.SiegelReductionConstants.ExistsMatrixIsUnit
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Arithmetic.MatrixConditionSubmonoidSingleData

private theorem matrixIdentity_1228 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = matrixInProof_283 U (τ.map Complex.im) := by
  ext i j
  simp [matrixInProof_283, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem matrixEqDet_31 {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (matrixInProof_283 U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [matrixInProof_283, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem matrixIdentity_1147 {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem rangeAct {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {subringInProof_20 : ℝ} (hcJ : 0 < subringInProof_20)
    (hJImpl : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, MatrixDiagonalCondition_2 Y →
      (∀ x : Fin (g + 1) → ℝ, subringInProof_20 * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → subringInProof_20 * Y i i ≤ Y j j) ∧ ∀ i j, subringInProof_20 * |Y i j| ≤ Y i i) :
    MatrixSiegelCondition_53 (g + 1) M (subringInProof_20 / 2) := by
  intro τ hτ
  have hbdd := MatrixMatrixSymplecticGroupData.bddAboveGtAct (M := M) hτ
  have hNeInProof : (Set.range fun Γ : MatrixMatrixSymplecticGroupData (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, MatrixMatrixSymplecticGroupData.reflImpl (g + 1) M, rfl⟩
  have hpos : 0 < (((MatrixMatrixSymplecticGroupData.reflImpl (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup hNeInProof (half_lt_self hs)
  have isSymmInProof_32 : SiegelImpl (Γ₀.act τ) := Γ₀.siegelAct hτ
  obtain ⟨U, hU, hLe_75⟩ := existsMatrixIsUnit_3 isSymmInProof_32.2
  obtain ⟨Γ₁', hSmulRe⟩ := existsSiegelAct hM h4 hU
  have hτ₁ : SiegelImpl ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).siegelAct hτ
  have hCoeffMemExpBound_2 : ((Γ₁'.comp Γ₀).act τ).map Complex.im = matrixInProof_283 U ((Γ₀.act τ).map Complex.im) := by
    rw [MatrixMatrixSymplecticGroupData.actIdentity_6, hSmulRe _ isSymmInProof_32, matrixIdentity_1228]
  obtain ⟨hAct_5, hSmulRe_2⟩ := actEqMatrix_2 (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have hActIdentity_9 : ((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [MatrixMatrixSymplecticGroupData.actIdentity_6, hSmulRe_2 _ hτ₁]
  have hτ₂ : SiegelImpl ((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) := (hAct_5.comp (Γ₁'.comp Γ₀)).siegelAct hτ
  have hPowBound_84 : ((hAct_5.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = matrixInProof_283 U ((Γ₀.act τ).map Complex.im) := by
    rw [hActIdentity_9, matrixIdentity_1147, hCoeffMemExpBound_2]
  have schemeAt_6 : sSup (Set.range fun Γ : MatrixMatrixSymplecticGroupData (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [hPowBound_84, matrixEqDet_31 hU]
    exact h₀
  have hreImpl : |(((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [hActIdentity_9]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := hJImpl _ (hPowBound_84 ▸ hLe_75)
  by_cases hExpBound_9 : 1 / 2 ≤ (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(hAct_5.comp (Γ₁'.comp Γ₀)).toContDiffOnContDiffOnOpensPermData, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self hcJ.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at hExpBound_9
    obtain ⟨pullInProof_22, hActIdentity_11⟩ := actIdentity_12 (g := g) hM h4
    have h3 := (hActIdentity_11 _ hτ₂).2
    have hle : ((pullInProof_22.act ((hAct_5.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : MatrixMatrixSymplecticGroupData (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨pullInProof_22.comp (hAct_5.comp (Γ₁'.comp Γ₀)), rfl⟩
    have himImpl : 0 < (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hAbsReLeNormIdentity := abs_le.mp hreImpl
    have hlt : ‖((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((hAct_5.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((pullInProof_22.act ((hAct_5.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem reflSucc (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : MatrixSiegelCondition_53 g M (1 / arithmeticAbelianHeights_20 g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨ContDiffOnContDiffOnOpensPermData.reflImpl 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (arithmeticAbelianHeights_20 (g + 1) : ℝ) = 2 * arithmeticInProof_140 (g + 1) := by
      have h : arithmeticAbelianHeights_20 (g + 1) = 2 * arithmeticInProof_140 (g + 1) := by
        simp only [arithmeticAbelianHeights_20, arithmeticInProof_140]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / arithmeticAbelianHeights_20 (g + 1) = 1 / arithmeticInProof_140 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact rangeAct hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (valuePos_130 _)))
      fun _ hJImpl => hJImpl.mulBoundInProof_134

theorem oneDivPosCastPos : ArithmeticAbelianHeightsCondition_7 := fun g =>
  ⟨1 / arithmeticAbelianHeights_20 g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold arithmeticAbelianHeights_20; positivity)),
    fun _ hM h4 => reflSucc g hM h4⟩

end Arithmetic.AbelianHeights
