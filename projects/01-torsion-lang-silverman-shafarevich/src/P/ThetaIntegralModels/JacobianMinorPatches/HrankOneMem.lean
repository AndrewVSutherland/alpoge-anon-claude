module

public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

theorem hrankOneMem : IsDomainRankCondition := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.specialisesLeLogHeight n := fun c => by
    simpa using pow_mem (𝒟.oMembership_2 c) n
  have hDepPos_3 : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  have hd1Impl : 𝒟.formsInProof ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [BaseRedAlgebraMapOnFunData.formsInProof]
  have hsum : ∑ j, c (some j) • 𝒟.formsInProof (z j) = 0 := by
    have := congrArg 𝒟.formsInProof hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, hd1Impl, smul_zero,
      zero_add, map_zero] at this
    exact this
  have hNeInProof : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h0Impl : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h0Impl, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h0Impl j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeInProof, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end Arithmetic.AbelianHeights.PDerivationLifts
