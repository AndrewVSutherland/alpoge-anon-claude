import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.VarietiesOverNumberFields.LocalHeightSums.PtsLeEval2
import P.BombieriLangHeights.DivisorialModels.LogNonneg

noncomputable section
namespace Arithmetic.ErrSizeTheory
open NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.IdealSheafHeights Arithmetic.ExplicitHeights.LiftLangCondition

namespace RulesConditionUniformCondition

theorem abcStatementUniform (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : CompleteVarieties.NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : CompleteVarieties.NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) (leMaxRight : IdealSheafDataSupportCondition) (nInProof_5 : IdealSheafHeights.NumberFieldAffineOpensCondition) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (finrankInProof_28 : NumberFieldPointCondition G₀)
    (hE : NumberFieldDimCondition_2 (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    NumberFieldIdealSheafDataCondition_8 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := ArithmeticConditionCondition_14.ptsLeEval hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 finrankInProof_28
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg {B}
  refine ⟨B, Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl => ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hL0Impl := div_nonneg (logNonneg F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have hCm := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu hL0Impl))
  rw [he, add_mul]
  linarith

end RulesConditionUniformCondition

theorem formHeightInProof_4 : RulesConditionUniformCondition :=
  fun hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 _ finrankInProof_28 h =>
    RulesConditionUniformCondition.abcStatementUniform hL isIntegralInProof_181 containsSpecialLinearLog finrankInProof_22 hRankEqDim formHeightImpl finrankInProof_27 finrankInProof_25 finrankInProof_26 leMaxRight nInProof_5 (E := towerInProof_7) finrankInProof_28 h

end Arithmetic.ErrSizeTheory
