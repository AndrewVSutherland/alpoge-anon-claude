module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveFunctionFields.DivisorialForms.LogHeightLeLog

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem powBoundInProof_38 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨filterInProof_55, hj⟩ := hJImpl
  obtain ⟨-, -, -, hmono, -, -, -, -, hHmonoArithmetic_2, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G filterInProof_55
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := hHmonoArithmetic_2 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem framesCondition : FramesCondition_2 := by
  intro G G' hJImpl hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind heightLeFinrank hSpanGtWithLp hq applyNonneg_2 hchart hf hjacImpl
  classical
  let X : FramesCondition_2.MvPolynomialDenCondition r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.OrderReductionHypotheses g := ⟨hcard, hgen, hind, heightLeFinrank, hSpanGtWithLp, hq, applyNonneg_2, hchart, hf, hjacImpl⟩
  obtain ⟨h, hb, hW, hbdImpl⟩ := X.logHeightLeLog_3 hJImpl.1 hT hX
  refine ⟨h, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ ℤ _ _ h h).1 (powBoundInProof_38 hJImpl (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (hbdImpl F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast powBoundInProof_38 hJImpl (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast powBoundInProof_38 hJImpl (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end Corollaries.LogCotangent
