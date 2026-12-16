module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

private theorem aMemErase {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → addMonoidAlgebra_2 ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (filterCard_2 c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [filterCard_2, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => hNeInProof (by simp [h])⟩

theorem unfoldExistsNeZeroOfSumNeZero : LinearOrderCondition_2 := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J hJImpl => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold filterCard_2 at hJImpl
    obtain ⟨j, hj, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJImpl
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => hNeInProof (by simp [h])]
  · obtain ⟨j, -, ha⟩ := aMemErase ha
    exact hc.renamingZIdentity _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := aMemErase ha
    exact hc _ l a ha

end Arithmetic.AbelianHeights.UniformCechExactness
