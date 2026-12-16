module
public import P.VarietiesOverNumberFields.LocalHeightSums.PtsLeEval

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem formHeightInProof_8 (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) {G₀ : ℕ → ℕ} (finrankInProof_28 : NumberFieldPointCondition G₀) {G : ℕ → ℕ} (h : NumberFieldPointCondition_5 G) : NumberFieldClosedsCondition_4 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := ptsLeEval hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 finrankInProof_28 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg {G g}
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr r => ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXIdentity_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have hHcoordEachIdentity : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have hGLeMul : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le hHcoordEachIdentity))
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

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
