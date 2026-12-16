import P.EffectiveAbelianVarieties.RiemannForms.LevelFactorial
import P.EffectiveAbelianVarieties.RiemannForms.FactorialComputableFactorial
import P.EffectiveAbelianVarieties.TraceHeightBounds.NumberFieldMatrix
import P.EffectiveAbelianVarieties.RiemannForms.EvalIdentityFixCut
import P.EffectiveAbelianVarieties.LangSilvermanBound.LeSupMemRangeSuccIffNe

namespace ExplicitAbelianVarieties

open Height Module

theorem factorialDivisibility (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) :
    ∃ M C, ComputableCondition_2 M C ∧ ∀ g, factorialInProof_6 g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, mulNeZeroTwoNeZeroGt h, factorialDivisibility_2 e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * factorialInProof_6 g * M g ≠ 0 := mul_ne_zero (by unfold factorialInProof_6; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.logHeightIdentity_4 (ne g)
  have := e ▸ (hC g _ _ z.pNeEval L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem computableCondition_56 (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) : ComputableCondition_36 ∧ ComputableAddSubgroupCondition_4 :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  have k := computableCondition_43 factorialComputableFactorial_2 numberFieldMatrix h level
  ⟨k, levelFactorial k⟩

end ExplicitAbelianVarieties
