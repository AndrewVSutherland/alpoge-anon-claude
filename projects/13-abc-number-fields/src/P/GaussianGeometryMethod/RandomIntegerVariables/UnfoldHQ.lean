import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

theorem unfoldHQ : SubmoduleExpCondition := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MeasureSubgroupEquivCondition
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IndexOfDiscreteTheory.measureBound_2 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => measureInProof_4 (z α))).trans ?_
  refine add_le_add ht ((measureBound z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, measureIdentity_14, valueEqZero_39, le_refl]
  · exact measureLeExp (z α) (hQ α)

end Arithmetic.E.elimInr
