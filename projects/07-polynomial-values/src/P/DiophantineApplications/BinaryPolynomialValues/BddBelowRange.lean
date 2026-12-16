module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

theorem bddBelowRange : FewIfBelowNotOntoNatCondition := by
  intro xInProof_13 bddBelowInProof f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := bddBelowInProof f (xInProof_13 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end Arithmetic.Deduction.BinaryValues
