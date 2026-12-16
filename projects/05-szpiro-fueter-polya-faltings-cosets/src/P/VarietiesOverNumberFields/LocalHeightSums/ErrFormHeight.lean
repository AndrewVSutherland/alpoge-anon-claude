module
public import P.VarietiesOverNumberFields.LocalHeightSums.PtsLeEval

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem errFormHeight (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) {G₀ : ℕ → ℕ} (finrankInProof_28 : NumberFieldPointCondition G₀) {G : ℕ → ℕ} (h : NumberFieldPointCondition_2 G) : NumberFieldClosedsCondition := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := ptsLeEval (e := atSum G) (err := fun g d L ↦ L + G (g + d)) hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl
    finrankInProof_27 finrankInProof_25 finrankInProof_26 finrankInProof_28 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (atSum G g))
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr ↦ ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXIdentity_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr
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

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
