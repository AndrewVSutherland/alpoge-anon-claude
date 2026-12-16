import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module
open scoped NNReal

namespace LeOneIffEqZeroOrEqOneFinrankSupAddTheory

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem finiteDimensionalInProof_11 {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (h : SubmoduleSpanCondition_2 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, he, -⟩ := h
  subst he
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem submoduleEqZero_2 (hA : NormValuationMeanVData) (hB : ElimInrCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have hvImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V))) = logLeNatAbs (b.1 1) := by
    intro b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [integralIdentity]
  simp only [integralIdentity_2, hvImpl]
  exact ((hA.mean L Ω t hB).product 1 one_ne_zero).2

end LeOneIffEqZeroOrEqOneFinrankSupAddTheory

theorem degreeFiniteDimensional : MatrixConditionCondition_17 := by
  intro hA L Ω _ _ _ t hB V _ _ ν W a hW
  have hD := hA.degree L Ω t hB V V V
  have := LeOneIffEqZeroOrEqOneFinrankSupAddTheory.finiteDimensionalInProof_11 hW
  refine ⟨LeOneIffEqZeroOrEqOneFinrankSupAddTheory.submoduleEqZero_2 hA hB ν, fun a' ha h U hU => ?_, fun W' hW' hr h hd U hU => ?_,
    fun v hvImpl hv0Impl U hU => ?_⟩
  · have h1 := h U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)]
  · have : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have hrR : (finrank Ω W : ℝ) = finrank Ω W' + 1 := by exact_mod_cast hr
    by_cases hUW : U ≤ W'
    · have h1 := h U hUW
      rw [hrR]
      linarith
    · have hsup : U ⊔ W' = W := by
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hW')
        have hlt : W' < U ⊔ W' := lt_of_le_of_ne le_sup_right fun h => hUW (by rw [h]; exact le_sup_left)
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hU hW')
        omega
      have hsub := hD.elimBound_5 ν U W' (by rw [hsup]; exact hW)
      rw [hsup] at hsub
      have h1 := h (U ⊓ W') inf_le_right
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W'
      rw [hsup] at hdim
      have hFinrankIdentity_42 : (finrank Ω W : ℝ) + finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω U + finrank Ω W' := by
        exact_mod_cast hdim
      have h3 : (finrank Ω W' : ℝ) - finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω W - finrank Ω U := by
        linarith
      rw [h3] at h1
      linarith
  · have hl := (hD.line ν W v hW hvImpl hv0Impl).2
    have h1 : finrank Ω (Ω ∙ v) = 1 := finrank_span_singleton hv0Impl
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have h2 := Submodule.finrank_mono hU
    rw [h1] at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · have hU0Impl : U = ⊥ := Submodule.finrank_eq_zero.1 h0
      subst hU0Impl
      rw [h1, h0, LeOneIffEqZeroOrEqOneFinrankSupAddTheory.submoduleEqZero_2 hA hB ν, hl]
      simp
    · have extInProof : U = Ω ∙ v := Submodule.eq_of_le_of_finrank_eq hU (by rw [h0, h1])
      subst extInProof
      simp

end Arithmetic.FunctionFieldCurves.Height
