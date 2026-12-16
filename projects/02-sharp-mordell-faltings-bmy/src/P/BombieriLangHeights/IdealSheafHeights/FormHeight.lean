module
public import P.VarietiesOverNumberFields.LocalHeightSums.PtsLeEval2

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem errFormHeight_2 (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : CompleteVarieties.NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) (leMaxRight : IdealSheafDataSupportCondition) (nInProof_5 : IdealSheafHeights.NumberFieldAffineOpensCondition) {G₀ : ℕ → ℕ}
    (finrankInProof_28 : NumberFieldPointCondition G₀) {G : ℕ → ℕ} (h : ArithmeticCondition_60 G) : NumberFieldIdealSheafDataCondition_3 := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := ptsLeEval (e := atSum G) (err := fun g d L ↦ L + G (g + d)) hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl
    finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 finrankInProof_28 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (atSum G g))
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl ↦ ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have hdegImpl : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have hFinrankEqMemRange : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl)
  have hGLeMul : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) hFinrankEqMemRange
  have hbound := hC F P hP (Finset.mem_image_of_mem _ hFinrankEqMemRange) T j
  have hdivImpl : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast hGLeMul
  simp only [add_div] at hbound
  unfold logDiscr_9
  linarith

theorem formHeightSubmoduleSubfield_2 (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9)
    (finrankInProof_22 : NumberFieldDimCondition) (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition)
    (finrankInProof_25 : CompleteVarieties.NumberFieldAffineOpensCondition) (finrankInProof_26 : ClosedsSupportIdentityCondition) (leMaxRight : IdealSheafDataSupportCondition)
    (nInProof_5 : IdealSheafHeights.NumberFieldAffineOpensCondition) {G₀ : ℕ → ℕ} (finrankInProof_28 : NumberFieldPointCondition G₀) {G : ℕ → ℕ}
    (h : ArithmeticCondition_186 G) : NumberFieldIdealSheafDataCondition_9 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := ptsLeEval hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 finrankInProof_28 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg {G g}
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl r ↦ ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have hHcoordEachIdentity : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have hGLeMul : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le hHcoordEachIdentity))
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have hErrBound : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hGLeMul (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have hCm : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * submoduleSubfield_3.height P + C := key
    _ ≤ ε * submoduleSubfield_3.height P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14

namespace Arithmetic.CompleteVarieties.IdealSheafHeights

theorem formHeightInProof_2 : ArithmeticConditionCondition_14 :=
  fun hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 _ finrankInProof_28 _ ↦
    ⟨ArithmeticConditionCondition_14.errFormHeight_2 hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 finrankInProof_28,
      ArithmeticConditionCondition_14.formHeightSubmoduleSubfield_2 hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5
        finrankInProof_28⟩

end Arithmetic.CompleteVarieties.IdealSheafHeights
