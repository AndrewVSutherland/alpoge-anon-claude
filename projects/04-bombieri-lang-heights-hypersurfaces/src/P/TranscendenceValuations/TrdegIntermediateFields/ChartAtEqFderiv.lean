import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.DifferentialEqAevalAeval

set_option autoImplicit false
noncomputable section
namespace UniformPoints.SpanSpanOfTowerProdIcoConsecutiveTheory.C
open IntermediateField Set Module Submodule Filter

theorem chartAtEqFderiv (uniformPoints_43 : UniformPoints.C.TrdegSubmoduleCondition_2) (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) : UniformPoints.C.SubmoduleFiniteDimensionalCondition := by
  intro k K _ _ _ _ fg g n e U τ isUnitMemMaximalIdeal _ g1 t0 analyticAtGtPolynomial h
  refine differentialEqAevalAeval elimEqMonomial (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 analyticAtGtPolynomial h (fun F _ _ _ _ d totalDegreeIffEval g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((elimEqMonomial k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : UniformBounds.IntermediateFieldCharZeroCondition F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := isUnitMemMaximalIdeal
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, j0Impl, T, powerSeries, j', j1Impl, N, cn, b, l⟩ := uniformPoints_43 F K f1 g d e d0 _ f2 (UniformBounds.TrdegEqZeroIffSpanEqTheory.intermediateFieldAdjoin_14 g1 subset_span)
    have mvPolynomialInProof_22 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j0Impl.ne'
    refine ⟨F', ne, g', j, j0Impl, T / j, by positivity, ?_, j * j', Nat.mul_pos j0Impl j1Impl, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos powerSeries j1Impl).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, powMemUniformBounds, UniformBounds.finrankLeMinpoly, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ mvPolynomialInProof_22, UniformBounds.finrankLeMinpoly, UniformBounds.finrankLeMinpoly]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ mvPolynomialInProof_22]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, UniformBounds.finrankLeMinpoly, span_eq]
end UniformPoints.SpanSpanOfTowerProdIcoConsecutiveTheory.C
