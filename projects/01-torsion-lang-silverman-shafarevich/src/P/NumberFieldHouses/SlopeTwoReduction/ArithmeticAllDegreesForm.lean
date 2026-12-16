import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

private lemma xLeMul_3 {x t J L : ℝ} (hJImpl : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem arithmeticAllDegreesForm_19 : NumberFieldLogCondition_12 := by
  intro F _ _ ι s J z u τ U V hJImpl hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change varLocalHeight (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (U j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJImpl hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (V j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJImpl hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
